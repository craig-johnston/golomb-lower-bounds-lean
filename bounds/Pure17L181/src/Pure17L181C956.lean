import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step52659 : Forces 17 181 13 [1,3,12,0,0,0,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step52660 : Forces 17 181 13 [1,3,0,12,0,0,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x8616cc5a862d254a41c99e39482c518828c2),(666,p 0x85d64c5a85ad254a41c89e314824418820c2),(667,p 0x192d6b1a294a),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step88106 : Forces 17 181 15 [1,3,0,0,12,0,8,0,9,10,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step88107 : Forces 17 181 15 [1,3,14,0,12,0,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step88108 : Forces 17 181 15 [1,3,0,14,12,0,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x430b662d431692e520e4c831439882c518828c2),(370,p 0x430b662d431692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step108870 : Forces 17 181 16 [1,3,0,0,12,14,8,0,9,10,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step108871 : Forces 17 181 16 [1,3,15,0,12,14,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108872 : Forces 17 181 16 [1,3,0,15,12,14,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108873 : Forces 17 181 16 [1,3,0,0,12,14,8,15,9,10,0,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step108874 : Forces 17 181 16 [1,3,0,0,12,14,8,0,9,10,15,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step108875 : Forces 17 181 16 [1,3,0,0,12,14,8,0,9,10,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2141ac3a62d431692e520e250610828f2c518828c2),(477,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step108876 : Forces 17 181 16 [1,3,0,0,12,14,8,0,9,10,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88109 : Forces 17 181 15 [1,3,0,0,12,14,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108871⟩, step108872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108873⟩, True.intro⟩, True.intro⟩, step108874⟩, step108875⟩, step108876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88110 : Forces 17 181 15 [1,3,0,0,12,0,8,14,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(252,p 0x430ba62d4316916b40b59ca92628f2c518828c2),(440,p 0x430ba62d4316916b40b59c990628f2c518828c2),(251,p 0x2185b316a18b48b5a0990628f2c518828c2),(63,p 0x85d64b5a888e628b1c318818c2),(126,p 0x6d964b5a878c62891c318818c2),(315,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step108877 : Forces 17 181 16 [1,3,0,0,12,0,8,0,9,10,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step108878 : Forces 17 181 16 [1,3,15,0,12,0,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108879 : Forces 17 181 16 [1,3,0,15,12,0,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62c631431892e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step137267 : Forces 17 181 17 [1,3,0,0,12,15,8,0,9,10,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step137268 : Forces 17 181 17 [1,3,16,0,12,15,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step161350 : Forces 17 181 18 [1,3,0,16,12,15,8,0,9,10,14,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161351 : Forces 17 181 18 [1,3,17,16,12,15,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step161352 : Forces 17 181 18 [1,3,0,16,12,15,8,17,9,10,14,0,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2174c62c631424418820c2)] ?_
  decide +kernel

theorem step173608 : Forces 17 181 19 [1,3,0,16,12,15,8,0,9,10,14,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173609 : Forces 17 181 19 [1,3,18,16,12,15,8,0,9,10,14,17,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 50 ?_
  decide +kernel

theorem step173610 : Forces 17 181 19 [1,3,0,16,12,15,8,18,9,10,14,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 41 ?_
  decide +kernel

theorem step173611 : Forces 17 181 19 [1,3,0,16,12,15,8,0,9,10,14,17,18,6,5,2] [] Required := by
  refine collision 10 12 12 16 31 ?_
  decide +kernel

theorem step161353 : Forces 17 181 18 [1,3,0,16,12,15,8,0,9,10,14,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161354 : Forces 17 181 18 [1,3,0,16,12,15,8,0,9,10,14,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step137269 : Forces 17 181 17 [1,3,0,16,12,15,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161353⟩, step161354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137270 : Forces 17 181 17 [1,3,0,0,12,15,8,16,9,10,14,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step161355 : Forces 17 181 18 [1,3,0,0,12,15,8,0,9,10,14,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161356 : Forces 17 181 18 [1,3,17,0,12,15,8,0,9,10,14,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step173612 : Forces 17 181 19 [1,3,0,17,12,15,8,0,9,10,14,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173613 : Forces 17 181 19 [1,3,18,17,12,15,8,0,9,10,14,16,0,6,5,2] [] Required := by
  refine collision 2 4 4 7 35 ?_
  decide +kernel

theorem step173614 : Forces 17 181 19 [1,3,0,17,12,15,8,18,9,10,14,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step173615 : Forces 17 181 19 [1,3,0,17,12,15,8,0,9,10,14,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step161357 : Forces 17 181 18 [1,3,0,17,12,15,8,0,9,10,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161358 : Forces 17 181 18 [1,3,0,0,12,15,8,17,9,10,14,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step161359 : Forces 17 181 18 [1,3,0,0,12,15,8,0,9,10,14,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step137271 : Forces 17 181 17 [1,3,0,0,12,15,8,0,9,10,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161356⟩, step161357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137272 : Forces 17 181 17 [1,3,0,0,12,15,8,0,9,10,14,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step108880 : Forces 17 181 16 [1,3,0,0,12,15,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137268⟩, step137269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137271⟩, step137272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108881 : Forces 17 181 16 [1,3,0,0,12,0,8,15,9,10,14,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step137273 : Forces 17 181 17 [1,3,0,0,12,0,8,0,9,10,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step137274 : Forces 17 181 17 [1,3,16,0,12,0,8,0,9,10,14,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step137275 : Forces 17 181 17 [1,3,0,16,12,0,8,0,9,10,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x42835835ab2e520e4c831439882c518828c2),(370,p 0x42835835ab2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step137276 : Forces 17 181 17 [1,3,0,0,12,16,8,0,9,10,14,15,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step137277 : Forces 17 181 17 [1,3,0,0,12,0,8,16,9,10,14,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step137278 : Forces 17 181 17 [1,3,0,0,12,0,8,0,9,10,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step108882 : Forces 17 181 16 [1,3,0,0,12,0,8,0,9,10,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137274⟩, step137275⟩, True.intro⟩, step137276⟩, True.intro⟩, step137277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108883 : Forces 17 181 16 [1,3,0,0,12,0,8,0,9,10,14,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88111 : Forces 17 181 15 [1,3,0,0,12,0,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108878⟩, step108879⟩, True.intro⟩, step108880⟩, True.intro⟩, step108881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108882⟩, step108883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88112 : Forces 17 181 15 [1,3,0,0,12,0,8,0,9,10,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835874c5a862d25ca41c990628f2c518828c2),(477,p 0xd6b45ad621080c63091c318818c2),(952,p 0xb5ac318c)] ?_
  decide +kernel

theorem step88113 : Forces 17 181 15 [1,3,0,0,12,0,8,0,9,10,0,0,14,6,5,2] [] Required := by
  refine priced 10000 [(68,p 0x2184e5a862d25cb41ca92628f34518828c2),(685,p 0x2174d5a862d25ca41c990628f34518828c2),(69,p 0x2174d5a862d25ca41c990628f2c518828c2),(137,p 0xcb25ad44c841c78c628b1c318818c2),(274,p 0xcae5ad44c841c78c628b1c318818c2),(137,p 0xcae5ad444841c78c62891c318818c2),(68,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step71392 : Forces 17 181 14 [1,3,0,0,12,0,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88107⟩, step88108⟩, True.intro⟩, step88109⟩, True.intro⟩, step88110⟩, True.intro⟩, True.intro⟩, step88111⟩, step88112⟩, step88113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52661 : Forces 17 181 13 [1,3,0,0,12,0,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71392
  decide +kernel

theorem step88114 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,10,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41c520c4cf34618830c2),(4,p 0x86184d5a862d25cb41c520c44f34618830c2),(12,p 0x86174d5a862d25ca41c4a0c44f34518828c2),(8,p 0x85b64c5a85ad254941c420c3cb24418820c2),(4,p 0x1b6592d6a22420e3491c318818c2),(2,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step88115 : Forces 17 181 15 [1,3,14,0,0,12,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(10000,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step88116 : Forces 17 181 15 [1,3,0,14,0,12,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42eb262d42d692a4a0e21061e314824418820c2),(1666,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step108884 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,10,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step108885 : Forces 17 181 16 [1,3,15,0,14,12,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108886 : Forces 17 181 16 [1,3,0,15,14,12,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108887 : Forces 17 181 16 [1,3,0,0,14,12,8,15,9,10,0,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step108888 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,10,15,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step137279 : Forces 17 181 17 [1,3,0,0,14,12,8,0,9,10,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step137280 : Forces 17 181 17 [1,3,16,0,14,12,8,0,9,10,0,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step137281 : Forces 17 181 17 [1,3,0,16,14,12,8,0,9,10,0,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step137282 : Forces 17 181 17 [1,3,0,0,14,12,8,16,9,10,0,15,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x42835884e5a862d2316816b39134618830c2),(741,p 0x109cd619316a16b48d24418820c2),(370,p 0xd6b4b96b5091c318818c2)] ?_
  decide +kernel

theorem step137283 : Forces 17 181 17 [1,3,0,0,14,12,8,0,9,10,16,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step137284 : Forces 17 181 17 [1,3,0,0,14,12,8,0,9,10,0,15,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x19316a16b495250710830b24418820c2)] ?_
  decide +kernel

theorem step108889 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,10,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137280⟩, step137281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137282⟩, True.intro⟩, True.intro⟩, step137283⟩, True.intro⟩, step137284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108890 : Forces 17 181 16 [1,3,0,0,14,12,8,0,9,10,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88117 : Forces 17 181 15 [1,3,0,0,14,12,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108885⟩, step108886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108887⟩, True.intro⟩, True.intro⟩, step108888⟩, step108889⟩, step108890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88118 : Forces 17 181 15 [1,3,0,0,0,12,8,14,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x21861416a18b48c5a05ace4cf34618830c2),(51,p 0x21861356a18b48b5a05ace44f34618830c2),(100,p 0x2185f316a18b48b5a05ace44f34518828c2),(244,p 0x10c2e98b50c5a45ad044f34518828c2),(99,p 0x10c2e98b50c5a45ad044f2c518828c2),(300,p 0x85d64c5a85ad23cd24418820c2),(3,p 0x42cb25ad434b24318818c2),(8,p 0x3ecb25ad434b24318818c2),(180,p 0x3acb25ad434b24318818c2),(8,p 0x3acb25ad434b1c318818c2),(4,p 0x3acb25ad43491c318818c2),(140,p 0x36cb25ad43491c318818c2),(78,p 0xdb25ad62c91c318818c2),(27,p 0x64b5ac59218c6)] ?_
  decide +kernel

theorem step88119 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,10,14,0,0,6,5,2] [] Required := by
  refine priced 9997 [(256,p 0x430a0c5906287b1264c41c5a0c5533c718838c2),(770,p 0x2174c62c631454941c420c3cd24418820c2),(512,p 0x6cc63042102c91c318818c2),(257,p 0x318c162108)] ?_
  decide +kernel

theorem step108891 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,10,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step108892 : Forces 17 181 16 [1,3,15,0,0,12,8,0,9,10,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108893 : Forces 17 181 16 [1,3,0,15,0,12,8,0,9,10,0,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step137285 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,10,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step137286 : Forces 17 181 17 [1,3,16,0,15,12,8,0,9,10,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step137287 : Forces 17 181 17 [1,3,0,16,15,12,8,0,9,10,0,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x42735864c5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step137288 : Forces 17 181 17 [1,3,0,0,15,12,8,16,9,10,0,14,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step137289 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,10,16,14,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step137290 : Forces 17 181 17 [1,3,0,0,15,12,8,0,9,10,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step108894 : Forces 17 181 16 [1,3,0,0,15,12,8,0,9,10,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137286⟩, step137287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137288⟩, True.intro⟩, True.intro⟩, step137289⟩, True.intro⟩, step137290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108895 : Forces 17 181 16 [1,3,0,0,0,12,8,15,9,10,0,14,0,6,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(645,p 0x42835864c5a85ad23cd24418820c2),(322,p 0xd6b462d63491c318818c2),(1291,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step108896 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,10,15,14,0,6,5,2] [] Required := by
  refine priced 9996 [(317,p 0x2141ac20d5906a8735264c41c5a0c5513c718838c2),(635,p 0x42735854941c420c3cd24418820c2),(477,p 0xd6b442102c91c318818c2),(317,p 0x162108)] ?_
  decide +kernel

theorem step108897 : Forces 17 181 16 [1,3,0,0,0,12,8,0,9,10,0,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step88120 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,10,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108892⟩, step108893⟩, step108894⟩, True.intro⟩, True.intro⟩, step108895⟩, True.intro⟩, True.intro⟩, step108896⟩, True.intro⟩, step108897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88121 : Forces 17 181 15 [1,3,0,0,0,12,8,0,9,10,0,0,14,6,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step71393 : Forces 17 181 14 [1,3,0,0,0,12,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88115⟩, step88116⟩, step88117⟩, True.intro⟩, True.intro⟩, step88118⟩, True.intro⟩, True.intro⟩, step88119⟩, step88120⟩, step88121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52662 : Forces 17 181 13 [1,3,0,0,0,12,8,0,9,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71393
  decide +kernel

theorem step52663 : Forces 17 181 13 [1,3,0,0,0,0,8,12,9,10,0,0,0,6,5,2] [] Required := by
  refine priced 34 [(1,p 0x86184d5a862d2316816b3954cf34618830c2),(1,p 0x430ba6ad4316916b41344f34518828c2),(2,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step88122 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,10,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step88123 : Forces 17 181 15 [1,3,14,0,0,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step88124 : Forces 17 181 15 [1,3,0,14,0,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863125ca41c99e39482c518828c2),(666,p 0x216cc62c631454941c89e294824418820c2),(667,p 0x318c1a294a),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step108898 : Forces 17 181 16 [1,3,0,0,14,0,8,0,9,10,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step108899 : Forces 17 181 16 [1,3,15,0,14,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step137291 : Forces 17 181 17 [1,3,0,15,14,0,8,0,9,10,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137292 : Forces 17 181 17 [1,3,16,15,14,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step161360 : Forces 17 181 18 [1,3,0,15,14,16,8,0,9,10,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161361 : Forces 17 181 18 [1,3,17,15,14,16,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304210)] ?_
  decide +kernel

theorem step161362 : Forces 17 181 18 [1,3,0,15,14,16,8,17,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2174c62c631424418820c2)] ?_
  decide +kernel

theorem step161363 : Forces 17 181 18 [1,3,0,15,14,16,8,0,9,10,12,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step161364 : Forces 17 181 18 [1,3,0,15,14,16,8,0,9,10,12,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137293 : Forces 17 181 17 [1,3,0,15,14,16,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161363⟩, step161364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137294 : Forces 17 181 17 [1,3,0,15,14,0,8,16,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x4309cc58c62863124c831439882c518828c2),(666,p 0x10b66316318a22398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step137295 : Forces 17 181 17 [1,3,0,15,14,0,8,0,9,10,12,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step137296 : Forces 17 181 17 [1,3,0,15,14,0,8,0,9,10,12,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step108900 : Forces 17 181 16 [1,3,0,15,14,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137292⟩, True.intro⟩, True.intro⟩, step137293⟩, True.intro⟩, step137294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137295⟩, step137296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137297 : Forces 17 181 17 [1,3,0,0,14,15,8,0,9,10,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step137298 : Forces 17 181 17 [1,3,16,0,14,15,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step161365 : Forces 17 181 18 [1,3,0,16,14,15,8,0,9,10,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161366 : Forces 17 181 18 [1,3,17,16,14,15,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step161367 : Forces 17 181 18 [1,3,0,16,14,15,8,17,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2174c62c631424418820c2)] ?_
  decide +kernel

theorem step161368 : Forces 17 181 18 [1,3,0,16,14,15,8,0,9,10,12,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step161369 : Forces 17 181 18 [1,3,0,16,14,15,8,0,9,10,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137299 : Forces 17 181 17 [1,3,0,16,14,15,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161368⟩, step161369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137300 : Forces 17 181 17 [1,3,0,0,14,15,8,16,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x2185062c8314358918c41134618830c2),(167,p 0x42c98c58b1c318818c2),(1833,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step137301 : Forces 17 181 17 [1,3,0,0,14,15,8,0,9,10,12,16,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step137302 : Forces 17 181 17 [1,3,0,0,14,15,8,0,9,10,12,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step108901 : Forces 17 181 16 [1,3,0,0,14,15,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137298⟩, step137299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137301⟩, step137302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108902 : Forces 17 181 16 [1,3,0,0,14,0,8,15,9,10,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(417,p 0x1f64c62c78c628b1c318818c2),(417,p 0x1b64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step137303 : Forces 17 181 17 [1,3,0,0,14,0,8,0,9,10,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step137304 : Forces 17 181 17 [1,3,16,0,14,0,8,0,9,10,12,15,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step137305 : Forces 17 181 17 [1,3,0,16,14,0,8,0,9,10,12,15,0,6,5,2] [] Required := by
  refine priced 10000 [(333,p 0x42835839ab2e5a0e4c831439882c518828c2),(334,p 0x42835839ab2e520e4c731439882c518828c2),(666,p 0x109ad61525071e398a24418820c2)] ?_
  decide +kernel

theorem step161370 : Forces 17 181 18 [1,3,0,0,14,16,8,0,9,10,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step161371 : Forces 17 181 18 [1,3,17,0,14,16,8,0,9,10,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step161372 : Forces 17 181 18 [1,3,0,17,14,16,8,0,9,10,12,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 31 ?_
  decide +kernel

theorem step161373 : Forces 17 181 18 [1,3,0,0,14,16,8,17,9,10,12,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd58f2c518828c2)] ?_
  decide +kernel

theorem step161374 : Forces 17 181 18 [1,3,0,0,14,16,8,0,9,10,12,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137306 : Forces 17 181 17 [1,3,0,0,14,16,8,0,9,10,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161371⟩, step161372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137307 : Forces 17 181 17 [1,3,0,0,14,0,8,16,9,10,12,15,0,6,5,2] [] Required := by
  refine priced 10007 [(152,p 0x8506b0835641aa20d48d6a0b94629134618830c2),(1363,p 0x84d6b088e628b24418820c2)] ?_
  decide +kernel

theorem step137308 : Forces 17 181 17 [1,3,0,0,14,0,8,0,9,10,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step108903 : Forces 17 181 16 [1,3,0,0,14,0,8,0,9,10,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137304⟩, step137305⟩, True.intro⟩, step137306⟩, True.intro⟩, step137307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108904 : Forces 17 181 16 [1,3,0,0,14,0,8,0,9,10,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88125 : Forces 17 181 15 [1,3,0,0,14,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108899⟩, step108900⟩, True.intro⟩, step108901⟩, True.intro⟩, step108902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108903⟩, step108904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88126 : Forces 17 181 15 [1,3,0,0,0,14,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step88127 : Forces 17 181 15 [1,3,0,0,0,0,8,14,9,10,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step108905 : Forces 17 181 16 [1,3,0,0,0,0,8,0,9,10,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c9683954cf34618830c2),(4,p 0x2141ac20d58d6a8b96839544f34618830c2),(12,p 0x2141ac1cd58d6a8b94839344f34518828c2),(8,p 0x84d6b0a9283913cb24418820c2),(4,p 0xd6b4890838f3491c318818c2),(2,p 0x35ad10840d2c91c318818c2)] ?_
  decide +kernel

theorem step108906 : Forces 17 181 16 [1,3,15,0,0,0,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step108907 : Forces 17 181 16 [1,3,0,15,0,0,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x8506b073565cb41c99e39482c518828c2),(666,p 0x426b5854941c79e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step137309 : Forces 17 181 17 [1,3,0,0,15,0,8,0,9,10,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step137310 : Forces 17 181 17 [1,3,16,0,15,0,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step137311 : Forces 17 181 17 [1,3,0,16,15,0,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 31 ?_
  decide +kernel

theorem step137312 : Forces 17 181 17 [1,3,0,0,15,16,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step137313 : Forces 17 181 17 [1,3,0,0,15,0,8,16,9,10,12,14,0,6,5,2] [] Required := by
  refine priced 10007 [(152,p 0x8506b0835641aa20d48d6a0b94629134618830c2),(1363,p 0x84d6b088e628b24418820c2)] ?_
  decide +kernel

theorem step137314 : Forces 17 181 17 [1,3,0,0,15,0,8,0,9,10,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step108908 : Forces 17 181 16 [1,3,0,0,15,0,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137310⟩, step137311⟩, True.intro⟩, step137312⟩, True.intro⟩, step137313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108909 : Forces 17 181 16 [1,3,0,0,0,15,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine priced 9996 [(317,p 0x2141ac20d5906a8835264c41c5a0c5513c718838c2),(635,p 0x426b5854941c420c3cb24418820c2),(477,p 0xd6b442102c91c318818c2),(952,p 0x162108)] ?_
  decide +kernel

theorem step108910 : Forces 17 181 16 [1,3,0,0,0,0,8,15,9,10,12,14,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835839ab1ad51344f34518828c2),(1,p 0x109ad6113cb24418820c2)] ?_
  decide +kernel

theorem step108911 : Forces 17 181 16 [1,3,0,0,0,0,8,0,9,10,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88128 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108906⟩, step108907⟩, step108908⟩, step108909⟩, True.intro⟩, step108910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88129 : Forces 17 181 15 [1,3,0,0,0,0,8,0,9,10,12,0,14,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x21418b20c50d624c9683954cf2c518828c2),(513,p 0x6cc62ca92838f34b1c318818c2),(1795,p 0x64c62c890838f3491c318818c2),(257,p 0x318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71394 : Forces 17 181 14 [1,3,0,0,0,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88123⟩, step88124⟩, step88125⟩, step88126⟩, True.intro⟩, step88127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88128⟩, step88129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52664 : Forces 17 181 13 [1,3,0,0,0,0,8,0,9,10,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71394
  decide +kernel

end Pure17L181
