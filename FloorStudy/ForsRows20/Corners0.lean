import FloorStudy.ForsRows20.Schema

-- Source: certificates/fors-exclusion/data/q20.json
-- SHA-256: b42dd531665f826e680f52327ee19b912a8100a309e85da1b78ba8c7a1b25b87
namespace FloorStudy.ForsRows20

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def corners0 : List Corner :=
  ⟨1, 10, 18, 20, 0x3bcd7acac5662404ce7dac0fb4d37afb2d305e9eaf8136779f867d449c957a2293b4258b05158abec5af01adf9d52b8e36aecb2d03a5d753e78afbedabebe5db⟩ ::
  ⟨2, 19, 9, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000⟩ ::
  ⟨2, 38, 4, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000⟩ ::
  ⟨2, 95, 1, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000⟩ ::
  ⟨3, 21, 8, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000⟩ ::
  ⟨3, 27, 6, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000⟩ ::
  ⟨3, 63, 2, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000⟩ ::
  ⟨4, 47, 3, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000⟩ ::
  ⟨4, 94, 1, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000⟩ ::
  ⟨5, 11, 16, 21, 0x24bb4b6a3c9d540f59869281eaacd2556f120fdfe8d2fab780fc0c5f9b540c73d6bfc229dced9ae06b3e0e2f8dbca8019d1c7fed526c0654b129ec9cace8d⟩ ::
  ⟨5, 17, 10, 22, 0xffffffffffc36e3c2e0d816b65b1d6f0de7af3057fae4535f2d5b1a4996ace116fcbcebb786f3cf952afd0f650ddedd759a456e95b421c7eb9251e9a4ed91ccb⟩ ::
  ⟨6, 31, 5, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000⟩ ::
  ⟨6, 62, 2, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000⟩ ::
  ⟨6, 93, 1, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000⟩ ::
  ⟨7, 37, 4, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000⟩ ::
  ⟨8, 23, 7, 22, 0xffffffffffae0d9cb6c7011476f5d20059c8417ffa8c720c636e77a2404a31ef1a520a34088a0dbbe6004adfefdae9f240ce0e5256ffc55368581b32cd5440de⟩ ::
  ⟨8, 46, 3, 22, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000⟩ ::
  ⟨8, 92, 1, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000⟩ ::
  ⟨9, 61, 2, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000⟩ ::
  ⟨10, 13, 13, 22, 0xf4e5cd8eccd2f2af3fedbcc4c1f09be547951a3e648ea1eccbe063cf795a2a7cc4bcaf940d665bec265ce89d2df7070dd7d2890b454c74c9a99905⟩ ::
  ⟨10, 14, 12, 22, 0x3164c0e49a0c149708314e2f568d2f7e07d53509d7522315781f3a41d3d0606552b151139d137fb76be882025b9716710ade406cb695f031b5672f8c6⟩ ::
  ⟨10, 26, 6, 22, 0xffffceead96f9eaf41bb8f8bb2c73c48554535f8be51e464f4e3c1f9a4b34c6699cd3f9dd8323e0c56228632236ee59ca79ab0ce81afa3b31c185fada9036515⟩ ::
  ⟨10, 91, 1, 22, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000⟩ ::
  ⟨11, 9, 18, 20, 0x8801209fa5d2820feb86c761354cc9b9831d1d44d2833e66769700d0cbe830a5ec13232815a8a123b2b409ae978d55a3f0ec4571fb26⟩ ::
  ⟨11, 11, 15, 22, 0x4132eba86af1fe0c168eafb8d2c74cc0a8a2eb23e12f1fd5590ce67df6d0f7aa41ef8cb4b1e811b8970132f8051f667c91d7ec9188174d67⟩ ::
  ⟨12, 5, 19, 20, 0x21388113220e2c3e300d8e799b88758afff9a5d79fc1bc7d4518b80d675d760379af6df08c78b6447943bc19b7c3021c5099af95dee1b4362f2⟩ ::
  ⟨12, 8, 16, 22, 0x11883199dfcf661b033e805388b257f3482b83c571905b8f052690fce87bef7237f49a8b171ce267f8055d48db9985bab6a46313274988ac7⟩ ::
  ⟨12, 8, 18, 20, 0x11be81edcb187937c9b736b219d43559f65bf014f48be5329b2173a554df7adfc5342d34c93fcc83acd8c5d478d6d0082e47d98994ee8⟩ ::
  ⟨12, 9, 18, 19, 0x492081500dda39050f122b7e0e3f2168fa85e560cd3b9f7fb57c46ba4f6349a82c4a5ad49bacac834171715246ea5c17e6fd80c95a⟩ ::
  ⟨12, 10, 17, 21, 0x4b3cfd6c46f3ed533b10bd7df5c5636e866339b6bad49cce694a68b46ed793a4f8b6147d60e0875f1fc137a1754ac1fe963f9da841⟩ ::
  ⟨12, 12, 14, 22, 0x12a6a632d7206e28b1822a559f62051ea80738f22af229384dcebeae44b023492bd0eddbb3b00ce49641fb62c58f3673124ed2f32fbd4f2⟩ ::
  ⟨12, 13, 12, 22, 0xe19511696a54efb5a07fb11fc31b07bf2aeba7970ba0bd3625a7b2cab4a98a73f5e55161bf151a2679f7e47850bf15288fcdccd32dcfcb37add⟩ ::
  ⟨12, 15, 11, 22, 0x47c08d41f4f01472611e47742765b45588e4e64ac998e38940e31cb0b99f210f0e17fc1e0b188cef11d879e05328700707ccce81d737474b0e659⟩ ::
  ⟨12, 16, 10, 22, 0x333a78bd5028e7599e53cb3d80965008dc1dc36670b590f566e6f00458e38d71149d85bda955d550deb5181a7e7aeb7cff15b82f55292c2634ff0d02⟩ ::
  ⟨12, 18, 9, 22, 0x1343cefbcf7cdc6485e71aae0b08e2e7e5ecec2822665bc0ad548ed7d3ea3bb2b25e75e06fb394d3e179f43f70a04b8b320f02cf055d754c99f4e4ac594⟩ ::
  ⟨12, 20, 8, 22, 0x8a3f66b95102e79e93df529c6f96e1e6af2523e88b554d8890d645462270b12729d7359ea6f0b6e1d52e4fe5eb93010d6ede1a648598bde947b41baeec282⟩ ::
  ⟨12, 22, 7, 22, 0xb5efcdceedbf0de109c05ba65d4c0baf76a0c4a3c2ace31e3eae2f17e399dd199adbf527ee1c11a837f75a85c020751f29cb4bff1b3f410fe277683d109cd54⟩ ::
  ⟨12, 25, 6, 22, 0xa2537db9f1a2700fa208c69ccf438518306717576234c6cc6948c6cff6e0ff8481f58445f4215e0064e925f82b5a7947fbdcbcfbb15bf7a9aa4a9be7fd3f1e23⟩ ::
  ⟨12, 30, 5, 22, 0xfd709257ee3762fe672cfbeff193be13c445d679d329b57fec5bc470a836cd865e925b4ee0c9ca517caebefc390456f961b3f1a3fa3a9d8fdcfd04e12276d8f4⟩ ::
  ⟨12, 36, 4, 22, 0xffffbc0a292a70e9d91e485b268cc87346caf3eecc6d6a0aabb5d78ac8ce7c2b722adf4c2a289356ffa6f98940b6530caf44369f72da4e0577de9b4b923f2fca⟩ ::
  ⟨12, 45, 3, 22, 0xffffffffff5fab5401796f31a22a73e81f486e00104e3baff255a0ce86626a11b2a8b2ab1cf9415734b4a00677197f02233a969931c567ccf88c9d5f50d7c60f⟩ ::
  ⟨12, 60, 2, 22, 0xfffffffffffffffffffffd0715f2ae62f30b08369c871ebd6ec80d6cb55be5c101be64cd790afd99bfd2aec0ff813285db49e8477b80bb33a5f2da5b2ca20823⟩ ::
  ⟨12, 90, 1, 22, 0xffffffffffffffffffffffffffffffffffffffffffffc7adacf65b736feaf4830e9b6da2d3770b39f417bb6b1faa634a0e1e6cb4ec36b98362c6e16456eb143a⟩ ::
  ⟨13, 8, 18, 19, 0x13ba0d2af67faa6c9fa499dd7c969eee1445b214cbd740028d7bbd29a9013b559237c91db4b4839560d3dd641234c64bdb4fa610e8a⟩ ::
  []

theorem corners0_checked : ∀ r ∈ corners0, Corner.Checked r := by
  unfold corners0
  -- JSON index 0
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 1
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 2
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 3
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 4
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 5
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 6
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 7
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 8
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 9
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 10
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 11
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 12
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 13
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 14
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 15
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 16
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 17
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 18
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 19
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 20
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 21
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 22
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 23
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 24
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 25
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 26
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 27
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 28
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 29
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 30
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 31
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 32
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 33
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 34
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 35
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 36
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 37
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 38
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 39
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 40
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 41
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 42
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 43
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  simp

end FloorStudy.ForsRows20
