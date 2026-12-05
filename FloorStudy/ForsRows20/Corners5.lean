import FloorStudy.ForsRows20.Schema

-- Source: certificates/fors-exclusion/data/q20.json
-- SHA-256: b42dd531665f826e680f52327ee19b912a8100a309e85da1b78ba8c7a1b25b87
namespace FloorStudy.ForsRows20

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def corners5 : List Corner :=
  ⟨36, 5, 12, 21, 0x1000efd982e05b72b98b53a89bb4e1f1d608d71c8c31e9f02139a4eec1123e39840196c91229a21fcc8538353bceed0c707fac33e19570⟩ ::
  ⟨36, 6, 10, 21, 0x1001ee85ef2a86f65f7b0754a241ebef359c2e42c648320ff693db3ff99626c9bbe9ec21ae99c860bc228e54d4841b4331bb5dff40e87c⟩ ::
  ⟨36, 7, 2, 22, 0x40060883b33c6f5de7ccb5e28512681ecf0eb455f39a9cfc507178d9a8a5e1b5c3d26de85a5375cda2794edb5bc9f9ddb8da9325a17fda595b09e806b⟩ ::
  ⟨36, 7, 8, 21, 0x1003e226f0fb0d579bda5bdb8c0e118fa404f547a066770e18ee429d793e1249ab26b78df2e3a5ca1010a22eb71d4833ea2077661b22c3e⟩ ::
  ⟨36, 8, 7, 21, 0x1007b1164138bb4455a98fa9700d18515bec7f5614073d3e671c15322ddc3613c0b0d99274cc50eb40ad5183b43889e3920c853cfe72b12⟩ ::
  ⟨36, 9, 6, 21, 0x403b65e306afe98ab8e34d0d68ba2a8de78d6334a0e34f3f67435f1d1db0739bdf3caa21c8793df3e197d662aa50b56c19cfee7bce0aeac⟩ ::
  ⟨36, 11, 1, 22, 0x200547fa25d4f09d10fc8e9661909d5c924d32a46452600ee0f7c64648d895013a94bcedd4302cfebbe11a6d70958ecf7c4bb430306ee766ef9246b097⟩ ::
  ⟨36, 11, 5, 21, 0x206b8dc39f12671b4fc64ccc59feef408935bfe7574c969ec1b63748e10f5f39b4258c7c81ebf0680d2204ff9eb50430c61f15e60aaa316⟩ ::
  ⟨36, 13, 4, 21, 0x10a97a1ea46bc3fd13bbcffda1d8aed1dfe9657cdd2b9f82192282ad0d6bc4e4a7bc46397fe88827641a17fac217701fb747c04e681b74f9⟩ ::
  ⟨36, 17, 3, 21, 0x2ab32c0ac24d9207cd440a0983f949198e243b75690fa52fc0faedf5ac6f72ed2e666056932d890e869ac5243cdce704aad3a7f605f25aab⟩ ::
  ⟨36, 23, 2, 21, 0xfe7e06fb10fe75cbd347990fbc0c097c3be59c16707c207b34f4ef47b91d4792f5bba4d12bb49bf503c8ffbea8237bb654069d87af02a361f⟩ ::
  ⟨36, 34, 1, 21, 0x21a70d3a0de7e9f1821c98244fe739ebaaa221d3215a2c147dda2896157f6f06e856407930d38f3f27d6414091d92016cb7c46e76853fa8a5e819⟩ ::
  ⟨39, 1, 19, 20, 0x3fffffffff8000080000aaaa8aaaab555595554e888873334582d6d82d71a01ebd5b97c575da9ed324b67648ee2ec3224a74a7547df051a73dacfcb⟩ ::
  ⟨39, 2, 18, 20, 0x200003fffdc000200013fffb55555d5581bff787ffef832afe84a0e38447ab28fbe30612a27f731fc401bc740cc4100b7bcfe8f1a2db9a1df32⟩ ::
  ⟨39, 3, 17, 20, 0x400017ffe7800390037dfe0180423831d4e162f099a78dafceae9de4ce7383b0c2960e9089e3e4fb6e5d93005bcde2dbb433dad91ca9fa2⟩ ::
  ⟨39, 3, 18, 19, 0x80002fffe7000060022fff677ffed80b1afd06356d73e615b6c83352650675f0e8393e21acf63c1b2a343fff37aa12243e7c323a57f946⟩ ::
  ⟨39, 4, 14, 20, 0x20001bff0142c37e91b51c57cd61fece6aa7751a5b48428dbaad34f79ef2041873a82595e96d212adf2b99c0941f7e71a761fb8f307b05⟩ ::
  ⟨39, 5, 11, 20, 0x400077d8166de304e682a4b436842f2e2e02c0edbf3eaaa2bd23041cdc79ae4873170d614afd03bb37c971ba3d0266d7ddbc4c9db4c2d6⟩ ::
  ⟨39, 6, 9, 20, 0x8001ed02721ab7da254b5abfda53cfe0f89df38760b57aa3e20a7ca1d00a634b628b538d4f3c719ef888b79690b5eb96ac7987a60b2bf5⟩ ::
  ⟨39, 7, 8, 20, 0x2000f885be1de7595034d33f917b6e93d22b36409a52383df6fd79fe77a3580c012062f9bfff7d116d4f81d2d67e1e62f56b59a634e9c4⟩ ::
  ⟨39, 9, 6, 20, 0x800ed8e9f5949f8a6032d8f3fc0342024ff5f71a0fefe89de684f3563faa42e2a1d9b445bbc8d8098331aa635e49a8e7bb215f6deda9ba⟩ ::
  ⟨39, 10, 5, 20, 0x801b468cce731441720cb87f83b47e095ca2bfae83f5c05c721d4a401648cd58244da58a318fbc9a8ed6c1ff6638b1c89df2eebe8fff85e⟩ ::
  ⟨39, 12, 4, 20, 0x2015d8fb3dff69533a85d30d7e81735af89f23860f441434fddee24a2560ffab0167e9d97658ba2bc1c91bdb3336c4f369cb0176bee5c53c⟩ ::
  ⟨39, 15, 3, 20, 0x10309d00be4c2896949119cfbbf40c5c3edafb9d4d8605baf2ef0b8eb2b1557db6fb9081aa61954f1eeb7f313422a514ec0b41fef296a5e46⟩ ::
  ⟨39, 21, 2, 20, 0x8f818311b7344484ca98bbc6298df2dec9d5972eccfe0d027e72bae6e0ec8ace4f0c8a98b46bbd0c61c9e65c886a1bc8cd45bbc4d26ddf0d1⟩ ::
  ⟨39, 31, 1, 20, 0x518e7611ce8c7acd72269eb070af430576b817c1c75758ff317e88cbe2cec5cf87663ba285460a8e0faa9e7173be948521c841bf0899b707cbaa⟩ ::
  ⟨40, 1, 17, 22, 0x7ffffffffe0000200005555455555555595554f1110a6668a4fa2fa4f475086e52de80643403c48f6672ac12114fabc72db6667a67efd8100a3c67a⟩ ::
  ⟨40, 1, 18, 21, 0x3fffffffff8000080000aaaa8aaaab555595554e888873334582d6d82d71a01ebd5b97c575da9ed324b67648ee2ec3224a74a7547df051a73dacfcb⟩ ::
  ⟨40, 2, 8, 22, 0x100000fe00701017f2fd418b32b11673dadf645ed21812e43158a42e0bc60df368c082285a614df4aa122c4379171d18f2b6199c2ee87684f572b02e⟩ ::
  ⟨40, 3, 5, 22, 0x200005a17dbedce7269b8061cd917e1776e6c6ffa264a47727e76a0142cab7b1d4ec6c64125aa04c2f8173f0d6d2c8ae29ac97a1848a9662cbcf739f⟩ ::
  ⟨40, 4, 3, 22, 0x1000052e07d3e723904cf0eaa286768282bc073fa79565897187fae503e494c2fbff63e3eaa94cb3e44ca73885eb3d62d024580fb264fa280f68abd85⟩ ::
  ⟨40, 6, 2, 22, 0x10000d5c87e43e88d254285affa5146d13571f802b4ada7b5c93f7191b87f75cf9059d2fef47a938ad2d5a3d2c0b03d2a734f9c4dad686fa733feefad⟩ ::
  ⟨40, 9, 1, 22, 0x800091c5fa5b3b5cafac17bc924046e9898c413c60e601c413fbae0fd7e45d5ed4a04ad9e340d6f397d9dfd21c44058748dba54aad0dd72ebb4be9074⟩ ::
  ⟨44, 1, 14, 21, 0x3fffffffff8000080000aaaa8aaaab555595554e888873334582d6d82d71a01ebd5b97c575da9ed324b67648ee2ec3224a74a7547df051a73dacfcb⟩ ::
  ⟨44, 2, 6, 21, 0x1000000f807f07b9fc0e4bf9be575e6e02f2a63571c9db1bfea6f43ef0f1c749490dae908ee12fb44dc11e64e7ef941311da3755fa4edbe81ab87473⟩ ::
  ⟨44, 3, 4, 21, 0x1000002a2f7d666b5cbf0cd2dd4fa0ac679d5116d0033d7105e1d7496fe4c61983c47634bfef7266c2d7c6088ef251437f7fb201eb901a7961e220bc⟩ ::
  ⟨44, 5, 2, 21, 0x400001cd37e400af10b3fb77f4939a50b07fa7a5c1a4f1e22e298ecf31352c52fd06c9b51332a3cedf10badaec42f690699c056f1324dbc4cbb8967b⟩ ::
  ⟨44, 7, 1, 21, 0x200000f15ff0f4b4933760af45a1ac21d8557073316ff54061562c01d26606122f5c0990d616bd49f6bd3f443df552459dcff9b7f00731da84bdf4615⟩ ::
  ⟨48, 1, 10, 21, 0x3fffffffff8000080000aaaa8aaaab555595554e888873334582d6d82d71a01ebd5b97c575da9ed324b67648ee2ec3224a74a7547df051a73dacfcb⟩ ::
  ⟨48, 2, 4, 21, 0x10000000e07ff1f71f02d4daa9e334f720e57cce86c06ce263d639e6b33b7bd835b677b358d0e86de4108c56995573ab38545c8d39ce5a50b58fca0a⟩ ::
  ⟨48, 3, 2, 21, 0x40000006b7ff947868ac16e5b17f2dc17e3d5d4e51b42af73ecb6ed498fcd1fffc985ce5e0eeab609d13d0e40f83fcfedd232c021f7670e6a781e6f0⟩ ::
  ⟨48, 5, 1, 21, 0x800000165ffe99b82562ce06a512a680d8e9cde38c86d51a171bb908c332b211809142d48719412477918aed70c7556f68b411bba582d230f0fa713a⟩ ::
  ⟨52, 1, 4, 19, 0xfffffffff8000080002aaaa2aaaa555595555022210ccd11c71b1c7023c27b12b3dddbe0b63d5614b49759baab9531ed347bcc567b8be8d92938e18⟩ ::
  ⟨52, 2, 1, 19, 0x4000000007ffff7ff8aaac0aaca6a9e6aa61a8c36f3380d8333bc180ab1456d49375a27b74eb32e2026fe98207fbdfb6ba4ea12a88b29cc7922bb844⟩ ::
  []

theorem corners5_checked : ∀ r ∈ corners5, Corner.Checked r := by
  unfold corners5
  -- JSON index 220
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 221
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 222
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 223
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 224
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 225
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 226
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 227
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 228
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 229
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 230
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 231
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 232
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 233
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 234
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 235
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 236
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 237
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 238
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 239
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 240
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 241
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 242
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 243
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 244
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 245
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 246
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 247
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 248
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 249
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 250
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 251
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 252
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 253
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 254
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 255
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 256
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 257
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 258
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 259
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 260
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 261
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 262
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  -- JSON index 263
  refine (List.forall_mem_cons (p := Corner.Checked)).mpr ⟨?_, ?_⟩
  · decide +kernel
  simp

end FloorStudy.ForsRows20
