import FloorStudy.ForsRows20.Schema

-- Source: certificates/fors-exclusion/data/q20.json
-- SHA-256: b42dd531665f826e680f52327ee19b912a8100a309e85da1b78ba8c7a1b25b87
namespace FloorStudy.ForsRows20

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def corners1 : List Corner :=
  ⟨13, 9, 17, 21, 0x537e928ac4f9430d9f4dea3ad96262c5fa9d983a973581192802887b600e8609ab1177eb8d71d45b051ec54f6c72760b28e69cd941⟩ ::
  ⟨13, 9, 18, 18, 0x29d836c68cd96c5bcd6014af0b7151d0adfc58e02849a5df1b613a399e6f59b11e78f830fb4681d68a0319299f47868f726526d7⟩ ::
  ⟨13, 10, 16, 21, 0x58ae821a2185be93c54a57d7ddcb58f6e0f5e9ad3d133fb44ff1f23917bd4e5eb4567a232f338033b11385f0485ce5cf7f2bc9a3f1⟩ ::
  ⟨14, 7, 18, 21, 0x15cc3e836c751f022cdc53dee1fc760aa81393207f3a57aa1c3770491f912a1ebef44eff4b599a2b1badffbc5bda0e8054043b14d8e5⟩ ::
  ⟨14, 9, 16, 21, 0x6b5c28f283f54c2efc54409bf445ce9a7772256fe2f65ed219d83d2bb21fc3b8ba64157908f923848c2bf08aca64cb440fdab7fb65⟩ ::
  ⟨14, 9, 17, 20, 0x35cfdae5ced5b2b0f42bd0fcb0a81195d99509575006d2bf814df3093431edb84d669aa86f0e4ec0f5842c486260c8d064662f4b⟩ ::
  ⟨14, 10, 16, 20, 0x1e6439c793f2e2bed95f0feaa420763ed9484201b1bfc02b8673588ec28cc34117481a85e892b6990f045c12f2eac1810177e480⟩ ::
  ⟨14, 11, 15, 21, 0x453dc1a47b8824467ad7af0cf43a0d8774319d81d21944cc4d4e5e45c69fea77caf095d85e384d48e8833ae9da77345f805c711a⟩ ::
  ⟨14, 12, 13, 21, 0x2687dbca9a6bb889d9dcc1751174239eade4e2a1731dd3e14dcfb82959d2df3a86deaf33fc46eaa16f2890a05d826882f68b5e176a52⟩ ::
  ⟨14, 13, 12, 21, 0xa9aa21b566eec63321b0131fdc8cc9041bdcd708172d1450cee646929b1f8354774eb2cacb6c8beb2ee994e2e9302f4bf26882ec8c0b1⟩ ::
  ⟨14, 14, 11, 21, 0xaf4a2ccc19840aa99617e0d5b64c6901c3640118332c7b21f45cd76eb97b6b01670a1fb5e6c3230ca2a3e5fedb0fb019406bb8565d30e00⟩ ::
  ⟨14, 16, 10, 21, 0x2d64124b83b1f77b9a0c70349d49acb3a0767672fe1f2a3d1cfc8365cc502a17be35f738363f0fb80a15354abb260c5af6cb9e18fb130ece6⟩ ::
  ⟨14, 17, 9, 21, 0x38a4e03ac250e4eba1a0a2be89024e7ca21b0b63407e65309c375cfe46b806f0a7a1bf1cf8f4cfa4f6f617d020d4e51cff491862f88f4503d938⟩ ::
  ⟨14, 19, 6, 22, 0x173562f1b606e92a1345b13f1f7ebc72232f8802fea98bc411665dee1a29891be43e734149683c0c4da6d2ca8cf6f21d2a66167949ad99883e9c535d71c431⟩ ::
  ⟨14, 19, 8, 21, 0x2457d91108d89b80ab6ad6473916cb140480271c3a4b6298f67a345e1c1fb7716bba437df8ebecce85080e446981f705b6eaf45d1ba98c4f0ad5ca0⟩ ::
  ⟨14, 22, 7, 21, 0x1ef18e7aef53b34f3b93056220318711c3fd5559c6429432fe8d082499a615b714607624beda88cbf795870930d8287d1b38cf4ffc3122995d1a66bc12⟩ ::
  ⟨14, 25, 6, 21, 0x27a1d58c96885c2623e06170938e352eca5745a502e2b422bed4ae75b58ac851177ef3c79a67d01532d8b198413b1eeeba4779f284996cc0d0a12c60ef095⟩ ::
  ⟨14, 29, 5, 21, 0x64ad7ce2dac27dfd1cba845cef719873fa74fd96a16d09825a6734bfec18fa95f8063226135404b6ba5e050f7ac5275d0e5dae0ead8e7e95fd888ff888469a5⟩ ::
  ⟨14, 35, 4, 21, 0x8cffa81177164fbdd2c7a1b7c6960370f8b49216d88a25a8a3f184f4651fa06a7bc8b07626ff8b140e4f3bca83053b27f149d616cd757bae804dfca756317cf4⟩ ::
  ⟨14, 44, 3, 21, 0xfc4b1a72b4cf9c9e9fda65ed0249e2b61b1bdb26bc29d56b394f4cbc198cbb9358ecf6ed676dccb07293cd02f866f55c587c96762931680f97ae3c2ad185ee7c⟩ ::
  ⟨14, 59, 2, 21, 0xffff90a3ca24787c5d329b5148690bbac5af4cb96c5c5c937dae1ea774fb5e1ea755d64203cbf6fcfae4553249746da0747137ce32660c906312a5e1197b7117⟩ ::
  ⟨14, 67, 1, 22, 0xffffffffff114945006268ad863ec192ec00c2219dcdc3bd3126dc13a854e76948ae986459bee1e1c1b3a86e9c17bde0c69a3040f96b2c99bc7cf8fe217d1b7d⟩ ::
  ⟨14, 89, 1, 21, 0xfffffffffec2e7289b3fc164a3186ca07f217dd293ce260974c2626bedc53f183e9512cbbeeb99561f1d523c2d3daa88e4a64bd982e6b496328756b1fd2a16e8⟩ ::
  ⟨15, 4, 17, 22, 0x13198001a1e2e6a6bde2001d53fab02a2ac226259694be9b66b33b06aedbb481b2af870f213a1b4144d235c9ea9bbd7455d45ae808db4db76a4d7⟩ ::
  ⟨15, 8, 16, 17, 0x229d12cbaf3e72281826b158e0f6ac7c5213a15e608067c2474529770db4b20476323aae5738f3f87da312ad36e38b69d454df0f75c⟩ ::
  ⟨15, 9, 15, 19, 0xa99053c278246e6670f1c0b51adabbb6ba3530c9a1b73668c9e8a63746cf9fbdbbc3f514c7ed42f6b3112594ca827386c77888533c⟩ ::
  ⟨15, 9, 16, 16, 0x55028e3ca06c6eb22ebca3a2ba6b7931240d7f57fe8320f3e23417ca808865b055510df085db14f3a1b8cb4a5a62063ece1ec92b⟩ ::
  ⟨15, 11, 14, 19, 0x86f67230e38832b486c2d3e6e039b4cd0faaad3f6ec28ef39479c8c6f9742ac5ab83f49b714f9f5462c3db06945dc15cd6ef94ff⟩ ::
  ⟨15, 11, 15, 18, 0x10fc6efc45ac350646e79527a0e42812d8a75fadbbb1c751a9e119b58364889d92dc7a6731de80c28312ba27aad323eab51bc3⟩ ::
  ⟨15, 12, 13, 19, 0x5695f8e5c93d8b76617b95a3c96b2948a5eec90f818e84c15504cb990513c95300335e8dc61a4818955822e0adecb0a6314a09072⟩ ::
  ⟨15, 13, 12, 19, 0xdded8f0aa8b297ff9caaab84c03a4bc1e119a4a661e422be7c055799da924f223876a4b2a0c710dbb12b61dae85a70036dcfa63290⟩ ::
  ⟨15, 14, 11, 19, 0x8ab17026042267ea188af508980527a5c5f063fb7de2919a9a1f094a768c0311e1d9b91936d15e1341d333145f27e8517d05e3cc83f3⟩ ::
  ⟨15, 16, 10, 19, 0xdb599eb718e9d410602f8c93db66a9ad40dd865512bc79c2a1b2d4bdbe0ec1b301f717b7716aefaecd2ec99056e9c3b7a1d1c21abc58c⟩ ::
  ⟨15, 17, 9, 19, 0xd22b1a06c1a1bb6c8e446fcc4ec9e062c4b47f57b82a71801ee94e0da61ce8f7573893c291f81e494d7aad6186c8b846e75db804fd52fa31⟩ ::
  ⟨15, 19, 8, 19, 0x56d1424bf4dba695ada91da73d3c60c74fd6d6533d7f25e951e185422f05bc8d6e32ad9f3890330fbaa1699fa4212ff50621c3b1b11ef464274⟩ ::
  ⟨15, 22, 7, 19, 0x3df30edb4e9f417e214e473e0384e9065ff07b7cdd7ac73ed482982af9b8bb259746468e737a9d20b809caecfeb36e6d4744bedd1a0f54a770d651⟩ ::
  ⟨15, 25, 6, 19, 0xefb2585a4eb9bd18d96fcc336986fb54b3c04d1cf57cd4c3d81f3e7cc00f280384115c8c8f4b66c274ea3a7ca541e65d104b5cd3d47f0f789d7887060⟩ ::
  ⟨15, 29, 5, 19, 0x1d8f2d7d5413c122379b9572369c39f602221acc11d905fd97f699018623b4df5667a8386eb644fd6bc600554d61bc018b45326d537d917331f6413de52d6⟩ ::
  ⟨15, 35, 4, 19, 0x54951fa5f926a6a50803e87a5d561244db777b74aa944a2d59ea2911ac64842ea3d6ae9d9856782a0dc34d3fccf687b086a761793f45736b3b0716f04d012b5⟩ ::
  ⟨15, 44, 3, 19, 0x8365461a7206c46769469e116605c0a2230a0af73f92c454300dd3b26883289b4906b9372e624d282afd3951de1f521d3b32aa17e83fd2954ce50b02463eb685⟩ ::
  ⟨15, 58, 2, 19, 0xfb517e09dc4832561dbe997e411273d8df5f4162cb21694711699c5950302654e5259e02e80783b1cc883342f731f729b6d9b3b9df0952c1cd2eea4670822faf⟩ ::
  ⟨15, 88, 1, 19, 0xffff5bc61a1a8356b46d258624c1fa70fb592c086385a9d02d0cd4e72eac143a0c03a13c6d3432ca911d8856162b9883b266bb8edf99f21da48048e9f84efb0d⟩ ::
  ⟨16, 7, 16, 22, 0x2f2346f50bb97cf253d07c75677b18f8e448829baa8a4de7b2ce0fa3202543470a04e4fc56e9a9ae439abaf008445b21be13cee23f65⟩ ::
  ⟨16, 11, 11, 22, 0x619bf023684e956371601da6655c71c3d264c3b12f8fe554f2599439a25299e82ee22a244a2a0ab65ce8366778a963ffd56b2b45026e91⟩ ::
  []

theorem corners1_checked : ∀ r ∈ corners1, Corner.Checked r := by
  unfold corners1
  -- JSON index 44
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 45
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 46
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 47
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 48
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 49
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 50
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 51
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 52
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 53
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 54
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 55
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 56
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 57
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 58
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 59
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 60
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 61
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 62
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 63
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 64
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 65
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 66
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 67
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 68
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 69
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 70
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 71
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 72
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 73
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 74
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 75
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 76
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 77
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 78
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 79
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 80
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 81
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 82
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 83
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 84
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 85
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 86
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 87
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  simp

end FloorStudy.ForsRows20
