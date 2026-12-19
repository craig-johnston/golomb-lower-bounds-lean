import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53315 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step53316 : Forces 17 181 13 [1,3,12,0,0,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884206962108)] ?_
  decide +kernel

theorem step53317 : Forces 17 181 13 [1,3,0,12,0,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(83,p 0x8617cd5a862d25ca41c99e39482c518828c2),(667,p 0x8616cc5a862d25ca41c99e39482c518828c2),(250,p 0x85d64c5a85ad254a41c89e31482c418820c2),(250,p 0x85d64c5a85ad254941c89e314824418820c2),(500,p 0x192d6b1a294a),(500,p 0xb5ac318c)] ?_
  decide +kernel

theorem step89698 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89699 : Forces 17 181 15 [1,3,14,0,12,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step89700 : Forces 17 181 15 [1,3,0,14,12,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(270,p 0x430ba6ad431692e520e4c8314398834518828c2),(541,p 0x430b662d431692e520e4c831439882c518828c2),(270,p 0x430b262d431692a520e44731439882c518828c2),(541,p 0xb5ac318c)] ?_
  decide +kernel

theorem step112244 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step112245 : Forces 17 181 16 [1,3,15,0,12,14,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step112246 : Forces 17 181 16 [1,3,0,15,12,14,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x10c2d98b50c5a4b948389418420a2c518828c2),(555,p 0x8616cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step112247 : Forces 17 181 16 [1,3,0,0,12,14,9,15,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x86174c5a862d22d6816b38f2c518828c2),(666,p 0x216d9316a16b48b24418820c2)] ?_
  decide +kernel

theorem step112248 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,8,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step141917 : Forces 17 181 17 [1,3,0,0,12,14,9,0,10,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141918 : Forces 17 181 17 [1,3,16,0,12,14,9,0,10,8,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step141919 : Forces 17 181 17 [1,3,0,16,12,14,9,0,10,8,0,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c4a0c2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step141920 : Forces 17 181 17 [1,3,0,0,12,14,9,16,10,8,0,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step165089 : Forces 17 181 18 [1,3,0,0,12,14,9,0,10,8,16,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step165090 : Forces 17 181 18 [1,3,17,0,12,14,9,0,10,8,16,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177355 : Forces 17 181 20 [1,3,0,17,12,14,9,0,10,8,16,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177356 : Forces 17 181 20 [1,3,19,17,12,14,9,0,10,8,16,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 39 ?_
  decide +kernel

theorem step177357 : Forces 17 181 20 [1,3,0,17,12,14,9,19,10,8,16,15,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step177358 : Forces 17 181 20 [1,3,0,17,12,14,9,0,10,8,16,15,19,6,5,2] [] Required := by
  refine collision 8 11 11 13 34 ?_
  decide +kernel

theorem step174903 : Forces 17 181 19 [1,3,0,17,12,14,9,0,10,8,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165091 : Forces 17 181 18 [1,3,0,17,12,14,9,0,10,8,16,15,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174903
  decide +kernel

theorem step165092 : Forces 17 181 18 [1,3,0,0,12,14,9,17,10,8,16,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step165093 : Forces 17 181 18 [1,3,0,0,12,14,9,0,10,8,16,15,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141921 : Forces 17 181 17 [1,3,0,0,12,14,9,0,10,8,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step165089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165090⟩, step165091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141922 : Forces 17 181 17 [1,3,0,0,12,14,9,0,10,8,0,15,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step112249 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141918⟩, step141919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141920⟩, True.intro⟩, True.intro⟩, step141921⟩, True.intro⟩, step141922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112250 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,8,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89701 : Forces 17 181 15 [1,3,0,0,12,14,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112245⟩, step112246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112247⟩, True.intro⟩, True.intro⟩, step112248⟩, step112249⟩, step112250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89702 : Forces 17 181 15 [1,3,0,0,12,0,9,14,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(870,p 0x2185b316a18b48b5a0990628f2c518828c2),(144,p 0x10bac98b50b5a488e628b24418820c2),(145,p 0x10b6c96b50b5a478e628b1c318818c2),(290,p 0x7595cb5a878c62891c318818c2)] ?_
  decide +kernel

theorem step112251 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step112252 : Forces 17 181 16 [1,3,15,0,12,0,9,0,10,8,14,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step112253 : Forces 17 181 16 [1,3,0,15,12,0,9,0,10,8,14,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2184d62c631431892e520e4c831439882c518828c2),(555,p 0x2184d62c631431892e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141923 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,8,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step141924 : Forces 17 181 17 [1,3,16,0,12,15,9,0,10,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step165094 : Forces 17 181 18 [1,3,0,16,12,15,9,0,10,8,14,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step165095 : Forces 17 181 18 [1,3,17,16,12,15,9,0,10,8,14,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step165096 : Forces 17 181 18 [1,3,0,16,12,15,9,17,10,8,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step177359 : Forces 17 181 20 [1,3,0,16,12,15,9,0,10,8,14,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177360 : Forces 17 181 20 [1,3,19,16,12,15,9,0,10,8,14,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 39 ?_
  decide +kernel

theorem step177361 : Forces 17 181 20 [1,3,0,16,12,15,9,19,10,8,14,17,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 28 ?_
  decide +kernel

theorem step177362 : Forces 17 181 20 [1,3,0,16,12,15,9,0,10,8,14,17,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step174904 : Forces 17 181 19 [1,3,0,16,12,15,9,0,10,8,14,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165097 : Forces 17 181 18 [1,3,0,16,12,15,9,0,10,8,14,17,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174904
  decide +kernel

theorem step165098 : Forces 17 181 18 [1,3,0,16,12,15,9,0,10,8,14,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step141925 : Forces 17 181 17 [1,3,0,16,12,15,9,0,10,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165097⟩, step165098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141926 : Forces 17 181 17 [1,3,0,0,12,15,9,16,10,8,14,0,0,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x430a0c5906287312318818c3913c718838c2),(416,p 0x3ac98c58b1c318818c2),(834,p 0xe98c60b1c318818c2)] ?_
  decide +kernel

theorem step141927 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,8,14,16,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step141928 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,8,14,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112254 : Forces 17 181 16 [1,3,0,0,12,15,9,0,10,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141924⟩, step141925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141927⟩, step141928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112255 : Forces 17 181 16 [1,3,0,0,12,0,9,15,10,8,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141929 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,8,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141930 : Forces 17 181 17 [1,3,16,0,12,0,9,0,10,8,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step141931 : Forces 17 181 17 [1,3,0,16,12,0,9,0,10,8,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831439882c518828c2),(555,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141932 : Forces 17 181 17 [1,3,0,0,12,16,9,0,10,8,14,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step141933 : Forces 17 181 17 [1,3,0,0,12,0,9,16,10,8,14,15,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x10a0d60e6ac990628f2c518828c2),(527,p 0x10a0d60d6ac990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step141934 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,8,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112256 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141930⟩, step141931⟩, True.intro⟩, step141932⟩, True.intro⟩, step141933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112257 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,8,14,0,15,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x109cc58d62863125cb41c990628f34518828c2),(595,p 0x109cc58d62863125ca41c990628f34518828c2),(119,p 0x109cc58d62863125ca41c990628f2c518828c2),(238,p 0x3263164c841c78c628b1c318818c2),(119,p 0x63184c841c78c628b1c318818c2),(239,p 0x631844841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89703 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112252⟩, step112253⟩, True.intro⟩, step112254⟩, True.intro⟩, step112255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112256⟩, step112257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112258 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step112259 : Forces 17 181 16 [1,3,15,0,12,0,9,0,10,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step112260 : Forces 17 181 16 [1,3,0,15,12,0,9,0,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141935 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141936 : Forces 17 181 17 [1,3,16,0,12,15,9,0,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step141937 : Forces 17 181 17 [1,3,0,16,12,15,9,0,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c4a0c2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step141938 : Forces 17 181 17 [1,3,0,0,12,15,9,16,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(926,p 0x2141ac3662d4316916b40f2c518828c2),(185,p 0x109ad6192d6a16b48b1c318818c2),(370,p 0xe6b4b96b5091c318818c2),(1112,p 0x5ad6)] ?_
  decide +kernel

theorem step141939 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,8,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141940 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112261 : Forces 17 181 16 [1,3,0,0,12,15,9,0,10,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141936⟩, step141937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141938⟩, True.intro⟩, True.intro⟩, step141939⟩, True.intro⟩, step141940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112262 : Forces 17 181 16 [1,3,0,0,12,0,9,15,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step141941 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141942 : Forces 17 181 17 [1,3,16,0,12,0,9,0,10,8,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step141943 : Forces 17 181 17 [1,3,0,16,12,0,9,0,10,8,15,14,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831439882c518828c2),(555,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141944 : Forces 17 181 17 [1,3,0,0,12,16,9,0,10,8,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step141945 : Forces 17 181 17 [1,3,0,0,12,0,9,16,10,8,15,14,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x10a0d60e6ac990628f2c518828c2),(527,p 0x10a0d60d6ac990628d2c518828c2),(526,p 0x631818c6)] ?_
  decide +kernel

theorem step141946 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112263 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141942⟩, step141943⟩, True.intro⟩, step141944⟩, True.intro⟩, step141945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112264 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,8,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89704 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112259⟩, step112260⟩, True.intro⟩, step112261⟩, True.intro⟩, step112262⟩, True.intro⟩, True.intro⟩, step112263⟩, True.intro⟩, step112264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89705 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,8,0,0,14,6,5,2] [] Required := by
  refine priced 10002 [(175,p 0x2184e5a862d25cb41ca92628f2c518828c2),(527,p 0x216cc5a862d25ca41c88e628f2c518828c2),(175,p 0x1b64b5a85ad254941c78e628b1c318818c2),(1053,p 0x32b96b50942078c628b1c318818c2),(526,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step71591 : Forces 17 181 14 [1,3,0,0,12,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89699⟩, step89700⟩, True.intro⟩, step89701⟩, True.intro⟩, step89702⟩, True.intro⟩, True.intro⟩, step89703⟩, step89704⟩, step89705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53318 : Forces 17 181 13 [1,3,0,0,12,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71591
  decide +kernel

theorem step53319 : Forces 17 181 13 [1,3,0,0,0,12,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(190,p 0x8618505a872d264c41c5a0c5513c718838c2),(1048,p 0x85d64c5a85ad254941c420c3cd24418820c2),(286,p 0x6d95cb5a842102c91c318818c2),(190,p 0x192d6b162108),(476,p 0xc630294a),(191,p 0x294a)] ?_
  decide +kernel

theorem step53320 : Forces 17 181 13 [1,3,0,0,0,0,9,12,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(145,p 0x86184e5a862d2316816b3955512c518828c2),(145,p 0x430ba62d4316916b4154cf24418820c2),(1304,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step53321 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,8,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(85,p 0x861418b20c510624c9883975533c718838c2),(86,p 0x861418b20c50f624c9883975533c718838c2),(85,p 0x861418b20c50f624c9883975513c718838c2),(941,p 0x42d98c58c628a92838f3cb24418820c2),(171,p 0x1d64c62c990838f34b1c318818c2),(427,p 0xc6306962108),(256,p 0x294a)] ?_
  decide +kernel

theorem step89706 : Forces 17 181 15 [1,3,0,0,0,0,9,0,10,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step89707 : Forces 17 181 15 [1,3,14,0,0,0,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step89708 : Forces 17 181 15 [1,3,0,14,0,0,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step112265 : Forces 17 181 16 [1,3,0,0,14,0,9,0,10,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step112266 : Forces 17 181 16 [1,3,15,0,14,0,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step112267 : Forces 17 181 16 [1,3,0,15,14,0,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step141947 : Forces 17 181 17 [1,3,0,0,14,15,9,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141948 : Forces 17 181 17 [1,3,16,0,14,15,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a94838841868a41852082902),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step141949 : Forces 17 181 17 [1,3,0,16,14,15,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c4a0c2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step141950 : Forces 17 181 17 [1,3,0,0,14,15,9,16,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x10a0d619316a18b48d24418820c2),(2,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step141951 : Forces 17 181 17 [1,3,0,0,14,15,9,0,10,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141952 : Forces 17 181 17 [1,3,0,0,14,15,9,0,10,8,0,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112268 : Forces 17 181 16 [1,3,0,0,14,15,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141948⟩, step141949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141950⟩, True.intro⟩, True.intro⟩, step141951⟩, True.intro⟩, step141952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112269 : Forces 17 181 16 [1,3,0,0,14,0,9,15,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step112270 : Forces 17 181 16 [1,3,0,0,14,0,9,0,10,8,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5654a41c88e628d2c418820c2),(2,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step112271 : Forces 17 181 16 [1,3,0,0,14,0,9,0,10,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89709 : Forces 17 181 15 [1,3,0,0,14,0,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112266⟩, step112267⟩, True.intro⟩, step112268⟩, True.intro⟩, step112269⟩, True.intro⟩, True.intro⟩, step112270⟩, True.intro⟩, step112271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89710 : Forces 17 181 15 [1,3,0,0,0,14,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d254a41c420c3cd24418820c2),(1,p 0x16b58842059218c6),(1,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step89711 : Forces 17 181 15 [1,3,0,0,0,0,9,14,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x42835874d5a862d22d6816b39544f2c518828c2),(953,p 0x109ad619316a16b4913cb24418820c2),(476,p 0x6962108)] ?_
  decide +kernel

theorem step89712 : Forces 17 181 15 [1,3,0,0,0,0,9,0,10,8,14,12,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141ac20d58e6a8c96839544f34518828c2),(968,p 0x35ad10840d2c91c318818c2),(645,p 0x21081a59218c6),(1290,p 0x6962108)] ?_
  decide +kernel

theorem step89713 : Forces 17 181 15 [1,3,0,0,0,0,9,0,10,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4c9683954cf34618830c2),(4,p 0x109ab50c5a4b96839544f34618830c2),(12,p 0xe9ab50c5a4b94839344f34518828c2),(8,p 0xc98b50b5a4a9283913cb24418820c2),(4,p 0x64b5a8890838f3491c318818c2),(2,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71592 : Forces 17 181 14 [1,3,0,0,0,0,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89707⟩, step89708⟩, step89709⟩, step89710⟩, True.intro⟩, step89711⟩, True.intro⟩, True.intro⟩, step89712⟩, True.intro⟩, step89713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53322 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71592
  decide +kernel

theorem step53323 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,8,0,0,12,6,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step28803 : Forces 17 181 12 [1,3,0,0,0,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53316⟩, step53317⟩, step53318⟩, step53319⟩, True.intro⟩, step53320⟩, True.intro⟩, True.intro⟩, step53321⟩, step53322⟩, step53323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11949 : Forces 17 181 11 [1,3,0,0,0,0,9,0,10,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28803
  decide +kernel

theorem step53324 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,8,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step53325 : Forces 17 181 13 [1,3,12,0,0,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c84206962108)] ?_
  decide +kernel

end Pure17L181
