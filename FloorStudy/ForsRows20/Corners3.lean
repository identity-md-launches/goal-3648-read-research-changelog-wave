import FloorStudy.ForsRows20.Schema

-- Source: certificates/fors-exclusion/data/q20.json
-- SHA-256: b42dd531665f826e680f52327ee19b912a8100a309e85da1b78ba8c7a1b25b87
namespace FloorStudy.ForsRows20

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def corners3 : List Corner :=
  ⟨24, 6, 17, 21, 0xd386a1a7eeb4aa5f5c8ce1ca1cac3bae2d8854d215153fd196a616d054f8ab6849c4740e6891320b45ed706f9db0ce2f412197⟩ ::
  ⟨24, 7, 15, 21, 0x3199e1d4e83e0456b43747ae7d6671c16cace187be759e6069b0f4e03705c1ce8e005db9994c3eede71a2e6fa29792423abbed⟩ ::
  ⟨24, 8, 9, 22, 0xd0175d8ce94d8b1da02bb56f715f83521f6d9f8d95ace346c6b65eeb94619897fbd0412050758c6023fcfdea409ebd4cf2b900aff0ca7f⟩ ::
  ⟨24, 8, 13, 21, 0xd2245d7f5b8a5179c5753c81ea285a6d016013bad24eb7ab8e7455df0ee462278a17b80a39b81dba8ba2b75ea12d22ce4a6882⟩ ::
  ⟨24, 9, 8, 22, 0x1def7c35a10aded2d67657339fff9e0520a7ebcf794794f33cb6eaf3a1870ae0a184d71e77b1be04246662c52b751ed431e114e9afdb647⟩ ::
  ⟨24, 10, 7, 22, 0x124de8156bd87154b98cd0139183ddcd877d5023fcdf6e11c772a5b9aa557e34219eafe46210d9d92adfa6018ce3e6421a7865852fb2ab4a⟩ ::
  ⟨24, 11, 10, 21, 0x35623c536a25a72414326aca0d94e21834632c3393a76abb0e8c18bca19bdc3f0d1d7f547c7197f0459fac761bc57c7e7a595b⟩ ::
  ⟨24, 12, 9, 21, 0x26e984c255fcbb660edecefa812d5ada037282a80f50bb270d67558ed556ceb6322a539add08a0ee27188fe6a088e73f201b573⟩ ::
  ⟨24, 16, 4, 22, 0x585980e138af16bddc04ad56cd4692b75c898d2e78ace8fc427f826b951771a124c64f5165c4c09547475316d695e4a62704b81c384e554699e⟩ ::
  ⟨24, 20, 3, 22, 0x7a79ecf16f1bcd65b2373b261bf5b2791b860e82c66f899acef30a5445d2fc8c090fb737c5a466db701864d246b810e5a4548070d866e37479bc4⟩ ::
  ⟨24, 27, 2, 22, 0x2cd971ed6984e231b40d787beaab6b2594fb84808c092b73fb2b51d0e0ac0e56a80f3d892583c16c67cfc22e8d7d500bcec90648c7754631be06a8cf⟩ ::
  ⟨24, 31, 3, 21, 0x3c5400a984065f25c66e7e91443791a7b5a31be308e234613c936302d29c7ae5cd918c14bca9075a77ad1a5eca21b936906c352e3e8b698a8a⟩ ::
  ⟨24, 40, 1, 22, 0x42ce17e1661aa6c55c0f5368eafb46021cc7c366a12cad015110f8c3cdb8769471e7d39d6c13cbf2fbab92afe5fe7c4ba698aed340bfdb6badfc82ee28e⟩ ::
  ⟨24, 41, 2, 21, 0x456b11c0ba121f61e8e50b701af9c0f4845b69b8d4f3957638dd444aa8d2314281f2e07612aeb331884cb11437261d16b85f5d17ab156a81f53877⟩ ::
  ⟨24, 62, 1, 21, 0x5d5589984e8f4b18a29fa7995764b204743fd7fd58318b84b6aa52ddbe5290d0d5539efd41e5a2e768716da7e4051dce6165db9c375016e0a63b79c4a4⟩ ::
  ⟨26, 5, 18, 19, 0x13d9252617d59b100b8fc4a53cc2fabcb4ad51c7c04071cebd4d6a1763311c7429ffb690a4c88812723d3fb81435bb17bf204d1a2⟩ ::
  ⟨26, 6, 16, 21, 0x606ba772c9309dad9d9f2045a0808c87f5a3d2ae59d3ebb579f379dece9a642bc47ee1262d0632fca3c4211b856a52b1e7bbf73⟩ ::
  ⟨26, 6, 17, 20, 0x181af71fcea2203d528a749703898ce17203ff3666e653944447389a87dcd67c8b1a621723050e0269bf5dae399d4941dd0284⟩ ::
  ⟨26, 7, 14, 21, 0x20f17a0d8718318054e5a09748d81ff8ca45b0413aabcccf7191dfba36e03f30961d040e22e66008b42f37eeb854f6e324725ea⟩ ::
  ⟨26, 8, 12, 21, 0xce5ae6ff826def4f2f30e97c78a0e5f52576a4087ef797db4744d0053c439f84eeb6eac61e839d573ca511bfa4c7379e0e81211⟩ ::
  ⟨26, 9, 11, 21, 0x2decb09ab76dd37b7cb4f8aa28c8c7f006bb9526573be5a68ec7cb48fd239da51e1165546de399fc178ee42bd3d2ac131c09e48⟩ ::
  ⟨26, 10, 10, 21, 0x2d52f2bad69e9f3c3a7df68cc9f65810970d6eb08ad88545f92dcde55f363347112c53f15890e87cb07ed080c703cdf9030b626⟩ ::
  ⟨26, 11, 9, 21, 0xc160f36461162bffa9da0ef53ff6c23cb5ccf4dbde97c00d7a7edbed2494175d907ee587065c6c0e7926cd3698437c065950f84⟩ ::
  ⟨26, 13, 8, 21, 0x215987ddc4400a7b00568a4a51d05a3f2bc1a963d9e58972407ee9b7609053c0ae4ac596c9d1382e2d499ea881d01aa3102ecab⟩ ::
  ⟨26, 15, 7, 21, 0x70dfad80ead09dc7b1912f1f633730d17252b95d281098f1c2fad47e98fe8471e418eb5e80fd670503a25b12894fb86465a554c⟩ ::
  ⟨26, 17, 6, 21, 0x1ae1a7099450bb347bf4e03cd402bbb3052447f24ec69a2945d26b39d3dcd1bf1d102b735bbd1360f6b098025f4817f1e5a8902e4⟩ ::
  ⟨26, 20, 5, 21, 0x9e3567cd5d8d16c5248d8e283cb2e0bb8069a6053f29396d0d7371df91f0969b5762f822444c35c6c8bbcdd5122f9a02c964052e76⟩ ::
  ⟨26, 24, 4, 21, 0x215a54ec0eac75092b9a7aee8cf51fde19d39bebf80beb737f36db2aec4006c2819e3f57f9e796d1d5aca16aea65b18001b2bede1b0f3⟩ ::
  ⟨26, 30, 3, 21, 0x40abeb98abfafddd14c9f6bc8362d2811fb39cf93c6a910de263e7267d1850431eafb66bbfc5f9f482265776295614b7a043e946c895cbcf⟩ ::
  ⟨26, 40, 2, 21, 0x4489315f72ec0c1345a0401fd125c6549f1d03491abc847917b1db9e8f443e4f501f87b14e1b2b0379dc13aafca8d55e1307908e5199c1f81831⟩ ::
  ⟨26, 61, 1, 21, 0x10073c0a3d5c0534236baecb6c3fb5b77e8a1464aa07ba3e56e6c494fa3ad3a07bd8dcc811eaa0535c91bab3d1d0d61c6a4f5acd8a0ac231cfdf898f4⟩ ::
  ⟨27, 3, 17, 22, 0x4180fe640efc7b40dd33e246cd29e99e95d5e2b3d26afe193b406d8bb2eeacf9253beb3ae91305b3c0e26209cfb783a518e76a723f0dc29af0⟩ ::
  ⟨27, 4, 18, 21, 0x21c2ffdeab62a9915908b3a680e51f275a10dce43171f03b0b0bcbf9bfee4ef8aff44f826f44c9d5266f8ac9b5889a7e4ef68ae86da25⟩ ::
  ⟨27, 6, 12, 22, 0x27ebacbdd63919c38d04205be234d4206fb967a6894afab604fe073ce8b366227ae3106cb831b077ff8b9782e3cafc26f824369a6473b⟩ ::
  ⟨27, 7, 10, 22, 0xc122f2c414b5afb17488d3d0c809b677cb9f7d89cad1f24b239f8a24e143283795dc9b6fe6876bfe564a924f5e8ef43c98e1ce16c3299⟩ ::
  ⟨27, 11, 6, 22, 0x4ec005efc187cf1dcba36853103e53531b2e8e7697cbd8cbc930508a9ffea45cccbcd6774983db52a5c56b16a98d3b0234b7ff43bb003c6⟩ ::
  ⟨27, 13, 5, 22, 0x264c0c41c8f159a12ba1ae2777046d37ccc348769e866480702340ac8541ae91971afe9dd295822ede526cefb3cca9263a6d676cda1cf732⟩ ::
  ⟨27, 19, 3, 22, 0x6fdef1b34138999f131487c36b6f671c60fa969d340a0eb03e9fe12186af7b3e522199b621b440767f3707a46d6613b5ef3e62a68170721bbea⟩ ::
  ⟨27, 26, 2, 22, 0x149df74e4b2fa6f1a76668ab9cb60178743e7d10c35e12a06e5761bd9d0d86df5077aa6cf4e8e1a8e1785daeeb3b7b5be89d12f34650501bfa51f9⟩ ::
  ⟨27, 39, 1, 22, 0x3a6cacfafbea877340607b89697218ddb1f9c3242e917494b0b2064a38545cc9bd31890d459e3a62724959201b5f0ec3e8b759d28071b0318d4a41363⟩ ::
  ⟨28, 6, 15, 19, 0x47d65e85d8d1a386ebeb6047ada3c2066e8f55a3cf199c8492b156e184e91559f22411939351b4862d1625f11707840d1f98a923⟩ ::
  ⟨28, 6, 16, 18, 0x11f59dc923643dcd896f7da49c14ec626ff95e4da5ae28a052cf694ec6dc383229a5f75401dc57c4ad09f913190bdac770c54c8⟩ ::
  ⟨28, 7, 14, 19, 0x500aad749471f23b9a56265758836220f3ba1feab78e7e2bd3529f90d7761780a1441b98a52ee3a93690e5fddb242b91c41e5a⟩ ::
  ⟨28, 8, 12, 19, 0x182aa9bc46ff82fcde9da2c60696bf98472ff7651c7ab1b54217d4f670e38fe9efa3b66f26e9242d9aebd46c57383cd04ea2192⟩ ::
  []

theorem corners3_checked : ∀ r ∈ corners3, Corner.Checked r := by
  unfold corners3
  -- JSON index 132
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 133
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 134
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 135
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 136
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 137
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 138
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 139
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 140
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 141
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 142
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 143
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 144
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 145
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 146
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 147
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 148
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 149
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 150
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 151
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 152
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 153
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 154
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 155
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 156
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 157
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 158
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 159
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 160
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 161
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 162
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 163
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 164
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 165
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 166
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 167
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 168
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 169
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 170
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 171
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 172
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 173
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 174
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 175
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  simp

end FloorStudy.ForsRows20
