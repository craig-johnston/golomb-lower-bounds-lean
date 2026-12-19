import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17576 : Forces 14 118 10 [1,3,0,0,0,0,0,0,6,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49755344f34518828c2),(2,p 0xd9ab5154d13cd24418820c2),(2,p 0x1ab59344f3491c318818c2)] ?_
  decide +kernel

theorem step17577 : Forces 14 118 10 [1,3,9,0,0,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4aaa99e68a41852082902),(1,p 0xb5ac99e6962108),(1,p 0x79a294a)] ?_
  decide +kernel

theorem step17578 : Forces 14 118 10 [1,3,0,9,0,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baaaa2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

theorem step33009 : Forces 14 118 11 [1,3,0,0,9,0,0,0,6,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step33010 : Forces 14 118 11 [1,3,10,0,9,0,0,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step33011 : Forces 14 118 11 [1,3,0,10,9,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step62934 : Forces 14 118 12 [1,3,0,0,9,10,0,0,6,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step62935 : Forces 14 118 12 [1,3,11,0,9,10,0,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step62936 : Forces 14 118 12 [1,3,0,11,9,10,0,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step109278 : Forces 14 118 13 [1,3,0,0,9,10,11,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step148403 : Forces 14 118 14 [1,3,12,0,9,10,11,0,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148404 : Forces 14 118 14 [1,3,12,13,9,10,11,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148405 : Forces 14 118 14 [1,3,12,0,9,10,11,13,6,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step148406 : Forces 14 118 14 [1,3,12,0,9,10,11,0,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step109279 : Forces 14 118 13 [1,3,12,0,9,10,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148405⟩, True.intro⟩, True.intro⟩, step148406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109280 : Forces 14 118 13 [1,3,0,12,9,10,11,0,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step109281 : Forces 14 118 13 [1,3,0,0,9,10,11,12,6,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab40f34518828c2),(454,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step109282 : Forces 14 118 13 [1,3,0,0,9,10,11,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62937 : Forces 14 118 12 [1,3,0,0,9,10,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109279⟩, step109280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109281⟩, True.intro⟩, True.intro⟩, step109282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62938 : Forces 14 118 12 [1,3,0,0,9,10,0,11,6,8,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step62939 : Forces 14 118 12 [1,3,0,0,9,10,0,0,6,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step33012 : Forces 14 118 11 [1,3,0,0,9,10,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step62934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62935⟩, step62936⟩, True.intro⟩, True.intro⟩, step62937⟩, step62938⟩, True.intro⟩, True.intro⟩, step62939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62940 : Forces 14 118 12 [1,3,0,0,9,0,10,0,6,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62941 : Forces 14 118 12 [1,3,11,0,9,0,10,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step62942 : Forces 14 118 12 [1,3,0,11,9,0,10,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step109283 : Forces 14 118 13 [1,3,0,0,9,11,10,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step148407 : Forces 14 118 14 [1,3,12,0,9,11,10,0,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148408 : Forces 14 118 14 [1,3,12,13,9,11,10,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step185619 : Forces 14 118 18 [1,3,12,0,9,11,10,13,6,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185620 : Forces 14 118 18 [1,3,12,17,9,11,10,13,6,8,0,5,2] [] Required := by
  refine collision 3 6 6 10 37 ?_
  decide +kernel

theorem step185621 : Forces 14 118 18 [1,3,12,0,9,11,10,13,6,8,17,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step182877 : Forces 14 118 17 [1,3,12,0,9,11,10,13,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step185619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177123 : Forces 14 118 16 [1,3,12,0,9,11,10,13,6,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182877
  decide +kernel

theorem step167089 : Forces 14 118 15 [1,3,12,0,9,11,10,13,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step177123
  decide +kernel

theorem step148409 : Forces 14 118 14 [1,3,12,0,9,11,10,13,6,8,0,5,2] [] Required := by
  refine advance 8 10 ?_ step167089
  decide +kernel

theorem step148410 : Forces 14 118 14 [1,3,12,0,9,11,10,0,6,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109284 : Forces 14 118 13 [1,3,12,0,9,11,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148409⟩, True.intro⟩, True.intro⟩, step148410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109285 : Forces 14 118 13 [1,3,0,12,9,11,10,0,6,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step109286 : Forces 14 118 13 [1,3,0,0,9,11,10,12,6,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab40f34518828c2),(454,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step109287 : Forces 14 118 13 [1,3,0,0,9,11,10,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62943 : Forces 14 118 12 [1,3,0,0,9,11,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109284⟩, step109285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109286⟩, True.intro⟩, True.intro⟩, step109287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62944 : Forces 14 118 12 [1,3,0,0,9,0,10,11,6,8,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step62945 : Forces 14 118 12 [1,3,0,0,9,0,10,0,6,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33013 : Forces 14 118 11 [1,3,0,0,9,0,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step62940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62941⟩, step62942⟩, True.intro⟩, step62943⟩, True.intro⟩, step62944⟩, True.intro⟩, True.intro⟩, step62945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33014 : Forces 14 118 11 [1,3,0,0,9,0,0,10,6,8,0,5,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step33015 : Forces 14 118 11 [1,3,0,0,9,0,0,0,6,8,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step17579 : Forces 14 118 10 [1,3,0,0,9,0,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step33009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33010⟩, step33011⟩, True.intro⟩, step33012⟩, step33013⟩, step33014⟩, True.intro⟩, True.intro⟩, step33015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33016 : Forces 14 118 11 [1,3,0,0,0,9,0,0,6,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step33017 : Forces 14 118 11 [1,3,10,0,0,9,0,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step62946 : Forces 14 118 12 [1,3,0,10,0,9,0,0,6,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step62947 : Forces 14 118 12 [1,3,11,10,0,9,0,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step62948 : Forces 14 118 12 [1,3,0,10,11,9,0,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step109288 : Forces 14 118 13 [1,3,0,10,0,9,11,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109289 : Forces 14 118 13 [1,3,12,10,0,9,11,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830f18a40a51852882942),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step109290 : Forces 14 118 13 [1,3,0,10,12,9,11,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step148411 : Forces 14 118 14 [1,3,0,10,0,9,11,12,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148412 : Forces 14 118 14 [1,3,13,10,0,9,11,12,6,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step148413 : Forces 14 118 14 [1,3,0,10,13,9,11,12,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step148414 : Forces 14 118 14 [1,3,0,10,0,9,11,12,6,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109291 : Forces 14 118 13 [1,3,0,10,0,9,11,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148412⟩, True.intro⟩, step148413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109292 : Forces 14 118 13 [1,3,0,10,0,9,11,0,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step62949 : Forces 14 118 12 [1,3,0,10,0,9,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109289⟩, True.intro⟩, step109290⟩, True.intro⟩, True.intro⟩, step109291⟩, True.intro⟩, True.intro⟩, step109292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109293 : Forces 14 118 13 [1,3,0,10,0,9,0,11,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step109294 : Forces 14 118 13 [1,3,12,10,0,9,0,11,6,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step109295 : Forces 14 118 13 [1,3,0,10,12,9,0,11,6,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step148415 : Forces 14 118 14 [1,3,0,10,0,9,12,11,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148416 : Forces 14 118 14 [1,3,13,10,0,9,12,11,6,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step148417 : Forces 14 118 14 [1,3,0,10,13,9,12,11,6,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step148418 : Forces 14 118 14 [1,3,0,10,0,9,12,11,6,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step109296 : Forces 14 118 13 [1,3,0,10,0,9,12,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148416⟩, True.intro⟩, step148417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109297 : Forces 14 118 13 [1,3,0,10,0,9,0,11,6,8,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62950 : Forces 14 118 12 [1,3,0,10,0,9,0,11,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109294⟩, True.intro⟩, step109295⟩, True.intro⟩, step109296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62951 : Forces 14 118 12 [1,3,0,10,0,9,0,0,6,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step33018 : Forces 14 118 11 [1,3,0,10,0,9,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step62946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62947⟩, True.intro⟩, step62948⟩, True.intro⟩, step62949⟩, step62950⟩, True.intro⟩, True.intro⟩, step62951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62952 : Forces 14 118 12 [1,3,0,0,10,9,0,0,6,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step62953 : Forces 14 118 12 [1,3,11,0,10,9,0,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step62954 : Forces 14 118 12 [1,3,0,11,10,9,0,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step109298 : Forces 14 118 13 [1,3,0,0,10,9,11,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step148419 : Forces 14 118 14 [1,3,12,0,10,9,11,0,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148420 : Forces 14 118 14 [1,3,12,13,10,9,11,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148421 : Forces 14 118 14 [1,3,12,0,10,9,11,13,6,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step148422 : Forces 14 118 14 [1,3,12,0,10,9,11,0,6,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109299 : Forces 14 118 13 [1,3,12,0,10,9,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148421⟩, True.intro⟩, True.intro⟩, step148422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109300 : Forces 14 118 13 [1,3,0,12,10,9,11,0,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step109301 : Forces 14 118 13 [1,3,0,0,10,9,11,12,6,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab40f34518828c2),(454,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step109302 : Forces 14 118 13 [1,3,0,0,10,9,11,0,6,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62955 : Forces 14 118 12 [1,3,0,0,10,9,11,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109299⟩, step109300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109301⟩, True.intro⟩, True.intro⟩, step109302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62956 : Forces 14 118 12 [1,3,0,0,10,9,0,11,6,8,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x366ad435691ab41528e612728f34618830c2),(454,p 0x366ad4356916b41524e610728d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step62957 : Forces 14 118 12 [1,3,0,0,10,9,0,0,6,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step33019 : Forces 14 118 11 [1,3,0,0,10,9,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step62952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62953⟩, step62954⟩, True.intro⟩, True.intro⟩, step62955⟩, step62956⟩, True.intro⟩, True.intro⟩, step62957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62958 : Forces 14 118 12 [1,3,0,0,0,9,10,0,6,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step62959 : Forces 14 118 12 [1,3,11,0,0,9,10,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step109303 : Forces 14 118 13 [1,3,0,11,0,9,10,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109304 : Forces 14 118 13 [1,3,12,11,0,9,10,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830f18a40a51852882942),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step109305 : Forces 14 118 13 [1,3,0,11,12,9,10,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step148423 : Forces 14 118 14 [1,3,0,11,0,9,10,12,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148424 : Forces 14 118 14 [1,3,13,11,0,9,10,12,6,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step148425 : Forces 14 118 14 [1,3,0,11,13,9,10,12,6,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step148426 : Forces 14 118 14 [1,3,0,11,0,9,10,12,6,8,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step109306 : Forces 14 118 13 [1,3,0,11,0,9,10,12,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148424⟩, True.intro⟩, step148425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109307 : Forces 14 118 13 [1,3,0,11,0,9,10,0,6,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62960 : Forces 14 118 12 [1,3,0,11,0,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109304⟩, True.intro⟩, step109305⟩, True.intro⟩, True.intro⟩, step109306⟩, True.intro⟩, True.intro⟩, step109307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109308 : Forces 14 118 13 [1,3,0,0,11,9,10,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step148427 : Forces 14 118 14 [1,3,12,0,11,9,10,0,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148428 : Forces 14 118 14 [1,3,12,13,11,9,10,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148429 : Forces 14 118 14 [1,3,12,0,11,9,10,13,6,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step148430 : Forces 14 118 14 [1,3,12,0,11,9,10,0,6,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step109309 : Forces 14 118 13 [1,3,12,0,11,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148429⟩, True.intro⟩, True.intro⟩, step148430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109310 : Forces 14 118 13 [1,3,0,12,11,9,10,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step109311 : Forces 14 118 13 [1,3,0,0,11,9,10,12,6,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab40f34518828c2),(454,p 0x366ad4356916b40f34518828c2)] ?_
  decide +kernel

theorem step109312 : Forces 14 118 13 [1,3,0,0,11,9,10,0,6,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62961 : Forces 14 118 12 [1,3,0,0,11,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109309⟩, step109310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109311⟩, True.intro⟩, True.intro⟩, step109312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62962 : Forces 14 118 12 [1,3,0,0,0,9,10,11,6,8,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xd9ab50d5a45ad044f2c518828c2),(477,p 0x5ad62c91c318818c2)] ?_
  decide +kernel

theorem step62963 : Forces 14 118 12 [1,3,0,0,0,9,10,0,6,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33020 : Forces 14 118 11 [1,3,0,0,0,9,10,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step62958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62959⟩, step62960⟩, step62961⟩, True.intro⟩, True.intro⟩, step62962⟩, True.intro⟩, True.intro⟩, step62963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33021 : Forces 14 118 11 [1,3,0,0,0,9,0,10,6,8,0,5,2] [] Required := by
  refine priced 10000 [(233,p 0x6cd5a86ad235682a51cc4cf34618830c2),(232,p 0x6cd5a86ad231682a51cc44f34518828c2),(233,p 0x6cd5a86ad22d682a51cc44d2c518828c2),(232,p 0x6cd5a86ad22d682a51cc3cd2c518828c2),(233,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step33022 : Forces 14 118 11 [1,3,0,0,0,9,0,0,6,8,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step17580 : Forces 14 118 10 [1,3,0,0,0,9,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step33016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33017⟩, step33018⟩, step33019⟩, True.intro⟩, step33020⟩, step33021⟩, True.intro⟩, True.intro⟩, step33022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33023 : Forces 14 118 11 [1,3,0,0,0,0,9,0,6,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step33024 : Forces 14 118 11 [1,3,10,0,0,0,9,0,6,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step33025 : Forces 14 118 11 [1,3,0,10,0,0,9,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step62964 : Forces 14 118 12 [1,3,0,0,10,0,9,0,6,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62965 : Forces 14 118 12 [1,3,11,0,10,0,9,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step62966 : Forces 14 118 12 [1,3,0,11,10,0,9,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step109313 : Forces 14 118 13 [1,3,0,0,10,11,9,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step148431 : Forces 14 118 14 [1,3,12,0,10,11,9,0,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148432 : Forces 14 118 14 [1,3,12,13,10,11,9,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step185622 : Forces 14 118 18 [1,3,12,0,10,11,9,13,6,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185623 : Forces 14 118 18 [1,3,12,17,10,11,9,13,6,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step185624 : Forces 14 118 18 [1,3,12,0,10,11,9,13,6,8,17,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step182878 : Forces 14 118 17 [1,3,12,0,10,11,9,13,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step185622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177124 : Forces 14 118 16 [1,3,12,0,10,11,9,13,6,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182878
  decide +kernel

theorem step167090 : Forces 14 118 15 [1,3,12,0,10,11,9,13,6,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step177124
  decide +kernel

theorem step148433 : Forces 14 118 14 [1,3,12,0,10,11,9,13,6,8,0,5,2] [] Required := by
  refine advance 8 10 ?_ step167090
  decide +kernel

theorem step148434 : Forces 14 118 14 [1,3,12,0,10,11,9,0,6,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step109314 : Forces 14 118 13 [1,3,12,0,10,11,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148433⟩, True.intro⟩, True.intro⟩, step148434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109315 : Forces 14 118 13 [1,3,0,12,10,11,9,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step109316 : Forces 14 118 13 [1,3,0,0,10,11,9,12,6,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109317 : Forces 14 118 13 [1,3,0,0,10,11,9,0,6,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step62967 : Forces 14 118 12 [1,3,0,0,10,11,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109314⟩, step109315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109316⟩, True.intro⟩, True.intro⟩, step109317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62968 : Forces 14 118 12 [1,3,0,0,10,0,9,11,6,8,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step62969 : Forces 14 118 12 [1,3,0,0,10,0,9,0,6,8,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33026 : Forces 14 118 11 [1,3,0,0,10,0,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step62964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62965⟩, step62966⟩, True.intro⟩, step62967⟩, True.intro⟩, step62968⟩, True.intro⟩, True.intro⟩, step62969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62970 : Forces 14 118 12 [1,3,0,0,0,10,9,0,6,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step62971 : Forces 14 118 12 [1,3,11,0,0,10,9,0,6,8,0,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step109318 : Forces 14 118 13 [1,3,0,11,0,10,9,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109319 : Forces 14 118 13 [1,3,12,11,0,10,9,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830f18a40a51852882942),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step109320 : Forces 14 118 13 [1,3,0,11,12,10,9,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step109321 : Forces 14 118 13 [1,3,0,11,0,10,9,12,6,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad22d682239482c518828c2)] ?_
  decide +kernel

theorem step109322 : Forces 14 118 13 [1,3,0,11,0,10,9,0,6,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62972 : Forces 14 118 12 [1,3,0,11,0,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109319⟩, True.intro⟩, step109320⟩, True.intro⟩, True.intro⟩, step109321⟩, True.intro⟩, True.intro⟩, step109322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109323 : Forces 14 118 13 [1,3,0,0,11,10,9,0,6,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step148435 : Forces 14 118 14 [1,3,12,0,11,10,9,0,6,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step148436 : Forces 14 118 14 [1,3,12,13,11,10,9,0,6,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step148437 : Forces 14 118 14 [1,3,12,0,11,10,9,13,6,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step148438 : Forces 14 118 14 [1,3,12,0,11,10,9,0,6,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step109324 : Forces 14 118 13 [1,3,12,0,11,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step148435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148437⟩, True.intro⟩, True.intro⟩, step148438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109325 : Forces 14 118 13 [1,3,0,12,11,10,9,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step109326 : Forces 14 118 13 [1,3,0,0,11,10,9,12,6,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109327 : Forces 14 118 13 [1,3,0,0,11,10,9,0,6,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62973 : Forces 14 118 12 [1,3,0,0,11,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step109323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109324⟩, step109325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109326⟩, True.intro⟩, True.intro⟩, step109327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62974 : Forces 14 118 12 [1,3,0,0,0,10,9,11,6,8,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xd9ab50d5a45ad044f2c518828c2),(477,p 0x5ad62c91c318818c2)] ?_
  decide +kernel

theorem step62975 : Forces 14 118 12 [1,3,0,0,0,10,9,0,6,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step33027 : Forces 14 118 11 [1,3,0,0,0,10,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step62970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62971⟩, step62972⟩, step62973⟩, True.intro⟩, True.intro⟩, step62974⟩, True.intro⟩, True.intro⟩, step62975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33028 : Forces 14 118 11 [1,3,0,0,0,0,9,10,6,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step33029 : Forces 14 118 11 [1,3,0,0,0,0,9,0,6,8,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step17581 : Forces 14 118 10 [1,3,0,0,0,0,9,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step33023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33024⟩, step33025⟩, step33026⟩, step33027⟩, True.intro⟩, step33028⟩, True.intro⟩, True.intro⟩, step33029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17582 : Forces 14 118 10 [1,3,0,0,0,0,0,9,6,8,0,5,2] [] Required := by
  refine priced 9996 [(288,p 0xd9ab50d5a46ad05554cf34618830c2),(65,p 0xd9ab50d5a46ad055544d2c518828c2),(512,p 0xd9ab50d5a45ad055544d2c518828c2),(64,p 0xd9ab50d5a45ad05533cd2c518828c2),(257,p 0x3cd2c91c318818c2)] ?_
  decide +kernel

theorem step17583 : Forces 14 118 10 [1,3,0,0,0,0,0,0,6,8,9,5,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step8413 : Forces 14 118 9 [1,3,0,0,0,0,0,0,6,8,0,5,2] [] Required := by
  refine splitGap ?_ step17576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17577⟩, step17578⟩, step17579⟩, step17580⟩, step17581⟩, step17582⟩, True.intro⟩, True.intro⟩, step17583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17584 : Forces 14 118 10 [1,3,0,0,0,0,0,0,6,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step17585 : Forces 14 118 10 [1,3,9,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

end Pure14L118
