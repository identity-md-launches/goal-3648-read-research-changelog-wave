import FloorStudy.ForsRows20.Schema

-- Source: certificates/fors-exclusion/data/q20.json
-- SHA-256: b42dd531665f826e680f52327ee19b912a8100a309e85da1b78ba8c7a1b25b87
namespace FloorStudy.ForsRows20

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def corners2 : List Corner :=
  ⟨16, 12, 10, 22, 0x119a51bee9e522c85142d2acba315d97b0b51f127750ccf27ea313493d24b65a0ae781b6b78ee8e9f837f09dd3a2527db41d532aa184b3ad⟩ ::
  ⟨16, 22, 5, 22, 0x2ea0bbc17daa43ec60bdf8b2200fd70db5c7ab225f61fa05d299c75b328c78c1d1e2ac31b2ba32e7aa704d60cc884cde30c52027dab959005af66b5d214⟩ ::
  ⟨16, 33, 3, 22, 0xbc1b2f690e0df3e7dc57abc8b5d264752d2fcb99e111b7d22c768561efe6420b99721e6d462382f49b4362552c2adf42174389178f73991b6b68881bc3d38bf⟩ ::
  ⟨16, 44, 2, 22, 0x93c1b77260a62feaddab83597807e1fe7d18a8f9d5e2e8d439759460d2cdb69d78fef5777b5c046a8b75941195f02544e6996ed49a02966ef173e97eaf35a27a⟩ ::
  ⟨16, 66, 1, 22, 0xfbaf91d56eb73ae5eee2b595866be23e308aaa531076fbac3d7ea6574ac199353a3fe4ef79822cbbcad72d7989765f019fd965ea36cdb1b6c4966664ca8f93fd⟩ ::
  ⟨18, 6, 16, 22, 0xa56558446515bb3a02f1b26923300c8f7bbb44b0fe9fb08590619741898a5a6f0f0004f1162ed9f63e332431d8d42afe919f2b487088⟩ ::
  ⟨18, 7, 17, 21, 0xad9c9bf76a8fe9b8a83d1c340ed7f9e6db7480387668b19db16d1b9fbac0071356dd94710830cfefa5ecbea078fdf2dfb08951b⟩ ::
  ⟨18, 8, 15, 22, 0x30995cdee058d2888dda64ebfe20ed6080209d57add4dc95632a7152556b454c4a1e611d7d8968a0226092a48af9cea6e6ad85fb⟩ ::
  ⟨18, 10, 12, 22, 0x11f3952930fea4b36118933a7072d777473bf02e236f98430f8546bee521c2f16047199e2853c9adb154a5c564ea3716ceff5ac027⟩ ::
  ⟨18, 13, 9, 22, 0x29afa87641f7dd4520938f1658d5562deeb403d0e495e9b50af518696a1c91a50a754f0c73c13d92403af01ae8a1afdbb9ac25f0d49be⟩ ::
  ⟨18, 26, 4, 22, 0x1e6b3c56c7b23c9feec01d382c28022f1eec77cab791abafc6a90a7c97621ffc2dc66397a6848fc99cb4452c91ad8687363fca183d8034f8ba8e50c4f⟩ ::
  ⟨18, 43, 2, 22, 0x7efa6838366313d3ec57dc55b8627d8fb6fa464cd3fb429fbee8198e6b9f7e3cd32a367e7954ebb3107e7b3663bf6cfc25e6e15c4fa937286e2671021956e3⟩ ::
  ⟨18, 65, 1, 22, 0x237425570c9bc1a6524c950f5c02e9d6442b3b72c7a943b8f188e3a8d99e09d8c3844dd53066807f52a76a7c75d5ca54ce3e30145a26b972783cbab6710fb199⟩ ::
  ⟨20, 1, 19, 22, 0x1ffffe0000355550aaab19998f82d9189573eae09e4b7eb90eecd9eef59662e731975a05f37999d8be4c494d17dd07b20410ea3d46d7cc231ba015e5a3c2⟩ ::
  ⟨20, 2, 18, 22, 0x1ffff30004555408005f209bd8bd171dd5c8090eb03960bfbbbfb229bdd843feaa16b80d417d17c54d2d8377b8c78e60922ed623b65b10bc5c841c08⟩ ::
  ⟨20, 5, 16, 22, 0x33fe7c86beeba9fdeacbe20ccad1fde738b8d636e872107e1901f604be424e687ff8fe46d3a2b8a34d62311ecf21969e01191d63aee9fe⟩ ::
  ⟨20, 7, 15, 22, 0x1b652d017542ded05228260d9a23e705b5ee4539cabbbf84588296f64e345bb52e48d450f34ff7d596d4b242285dd0c7e965a7a02⟩ ::
  ⟨20, 7, 16, 21, 0x36cd238bde07541367e779615a7ea4a7cac7491a99a0d1995aefcaf9313d881bf7bc1bd529303f51850fbbf678ec9f358b9cad0⟩ ::
  ⟨20, 8, 14, 22, 0x1027d2bfeb9e5b78daa344e73550bbec8877765acf96544a1124a42acbe9792c699ad5ed30ea6d0094df9861136ef4a832a15de0⟩ ::
  ⟨20, 9, 13, 22, 0x293368165a7be31da56293072eb9b8e6b767857ea435d3d4e7d4e69c3d551ff027725d05ebb70022a949014461137216daf8d7e⟩ ::
  ⟨20, 16, 7, 22, 0x19807723fc4c1faa0cb61e17a91efffe3eeaecc05f741af78c9567843fbec398f6020b95bf363b3db0ac7cec705c4ccaeee08dc618b95⟩ ::
  ⟨20, 32, 3, 22, 0x30518c7b315e2514c96699a897d9bbeec1d8608704267ae109190328c3b814062a69728a98e26ce016a83b35f0c129b540530adffeb1883e9b309aee⟩ ::
  ⟨20, 64, 1, 22, 0x3ae9ef88087f217ed56fe5bcf4cbc7a8a503e51d343ca441b40f4a66a518941b149d4cbd677f76a55a3345c32849f05c9a2c5ba34e5021b87de52002e5f7a6⟩ ::
  ⟨22, 4, 19, 20, 0xc8ffbed010afb1c59209de2d54a258ab28335ce37be761f0106eed44cf7bf0dc83b5dad5326e3f20e36e2d6ac9e5940469869de557c4c⟩ ::
  ⟨22, 5, 19, 19, 0x33c7e4d969cc3b185389859699f333ec67286db205c6f814f7e9cfac45f79eec068e3fee6445af984647b2cd2966ffb0c6d3bf436⟩ ::
  ⟨22, 6, 15, 22, 0xf72a12a676097ca1c86d84ad20c89fe5d7d0753c75a0c77799193afcd2664f0504dc573f2a03c6dfc4bf9330211892e166dfe397d8⟩ ::
  ⟨22, 6, 18, 21, 0x3dcca9b9aba11dfbdb04db42d7ad2e5264c4bfea119ac2a62fbececab0f6e483e3fa162f12379d27e453b712d99dbec72d3f1f⟩ ::
  ⟨22, 7, 14, 22, 0x2994c6c0caa0563833ca75d1840f97ffca990f57151d8ac74ad9d3ad97960bebe62e1dcb5871b3778952256a4099da7a6e010fba4⟩ ::
  ⟨22, 8, 13, 22, 0x1efbc3edbc3df8b2cae9d9ff74112f4e7107fdee3ccddf5589812de06d2e84239618dc64d37578e021796c0012fe6a7faee8d05a⟩ ::
  ⟨22, 9, 12, 22, 0x64fc1b0335113ef7dfa0bb775a124946510c4ec5a582121e78deb2563ee1d48e88d840b09e3863184f7155db103d11de4f28b5e⟩ ::
  ⟨22, 10, 11, 22, 0x590d478e994795b923600f8206cdb8c364a505e3429d42c936aa0e75c7adf15c188dfdddd2be196c1ee5c19fe70ac6b4bcf4ca8⟩ ::
  ⟨22, 11, 10, 22, 0x15052351e9ace34ca21967762df484fb35268a69d62d79aeb6c576b38cb94442779d1017e15cbeb09c286c24de93836533af8d5c⟩ ::
  ⟨22, 12, 9, 22, 0x14f5f710bd0c923e8ff200b8dbf22b1478d5fff6d10211cf8d51f560c7e505cc126a56b828fece7fce2c9c8ed60c63f3473d3d6b3⟩ ::
  ⟨22, 14, 8, 22, 0x187d73629baee64a9edfdb0e68326c37fcd9c76714900b326514a10407a8d0e5b5ae0383b25739779f0249624ed54022044a3ec52⟩ ::
  ⟨22, 15, 7, 22, 0x34017cbd3ad02f2abd0d9fdcacffda7a1ed9094b0ca35b7712fe60c520162c073d35c8a8e91c8fdc76f16c207e99932ae886bb25b44⟩ ::
  ⟨22, 18, 6, 22, 0x287c2f21102aef3039d9864aae7a0f6fa066a59eb434e6deff038d85b36566565e3f9b51dc5a1ad5f516b1be47640c72a021375956bc⟩ ::
  ⟨22, 21, 5, 22, 0x6139268a3eec7b45180eb5066ce12fe9055e0c58dfb379bda654604454e6d1884ba477c933b380cf4fb65931fe93c5ddb3464c93149737⟩ ::
  ⟨22, 25, 4, 22, 0x66eb50be567107f7a79bcd4e211bc2863bb9d58c1f01418e864cc6ac8a046d3f4d52e289c28a34d1da13a112879c4e0b1c052dedb300491a4⟩ ::
  ⟨22, 31, 3, 22, 0x1dbddd9b46d6407523dc9d1d1d16cacc0b79408d2186e1e220445627aa954113d7ac8ab61763822e2bfb6f90b16ffcfdeeee73e505d3e0f8ae242⟩ ::
  ⟨22, 42, 2, 22, 0xcacf81dd3330359d7b2f329d5e4a358b71e01c699d0bd6422c6ca9bee2cc620e477ce4efbeee25dc34fbcfa050dd611247ab90975053c5eb4c7d0e03⟩ ::
  ⟨22, 63, 1, 22, 0x3c28a900bb40c8c57ae303d10d9e13c584ba723d4f4ccf94f91d05b17e33aa1a553eaeadb565e6ab7703ff5747afa14b168e8811a12e5ab9fbf83fd2a98e⟩ ::
  ⟨24, 4, 19, 19, 0x1760fd2f5c77230541f1d41076444c821aa731b1b473e60a2a6eea0aac30b17d4758c39be1e9b67f8a0fa7450c60c6ce2305a99d2e95f⟩ ::
  ⟨24, 5, 15, 22, 0x413352b5e3f00cc150e5348309109beedd912206c72e1733fb610d6dfe29f167e4fb931bcfb5b65a6b00c35734e377b6bc3ff78ada674⟩ ::
  ⟨24, 5, 18, 20, 0x826808513ba688cfbcbc86a4f9466e47b0b11df7b298d8b2c28b2423f7d2c59880f239f87ef216580618a86c1028fa13b12c4fa43⟩ ::
  []

theorem corners2_checked : ∀ r ∈ corners2, Corner.Checked r := by
  unfold corners2
  -- JSON index 88
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 89
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 90
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 91
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 92
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 93
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 94
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 95
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 96
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 97
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 98
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 99
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 100
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 101
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 102
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 103
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 104
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 105
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 106
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 107
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 108
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 109
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 110
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 111
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 112
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 113
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 114
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 115
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 116
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 117
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 118
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 119
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 120
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 121
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 122
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 123
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 124
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 125
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 126
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 127
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 128
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 129
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 130
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 131
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  simp

end FloorStudy.ForsRows20
