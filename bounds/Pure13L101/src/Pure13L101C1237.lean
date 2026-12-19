import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37184 : Forces 13 101 9 [1,6,0,0,0,3,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78422 : Forces 13 101 10 [1,6,8,0,0,3,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78423 : Forces 13 101 10 [1,6,8,9,0,3,0,4,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step138745 : Forces 13 101 11 [1,6,8,0,9,3,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138746 : Forces 13 101 11 [1,6,8,10,9,3,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138747 : Forces 13 101 11 [1,6,8,0,9,3,10,4,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step138748 : Forces 13 101 11 [1,6,8,0,9,3,0,4,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step138749 : Forces 13 101 11 [1,6,8,0,9,3,0,4,0,5,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step78424 : Forces 13 101 10 [1,6,8,0,9,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step138745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138746⟩, True.intro⟩, True.intro⟩, step138747⟩, True.intro⟩, step138748⟩, True.intro⟩, step138749⟩, True.intro⟩
  decide +kernel

theorem step78425 : Forces 13 101 10 [1,6,8,0,0,3,9,4,0,5,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step78426 : Forces 13 101 10 [1,6,8,0,0,3,0,4,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step78427 : Forces 13 101 10 [1,6,8,0,0,3,0,4,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step37185 : Forces 13 101 9 [1,6,8,0,0,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step78422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78423⟩, step78424⟩, True.intro⟩, step78425⟩, True.intro⟩, step78426⟩, True.intro⟩, step78427⟩, True.intro⟩
  decide +kernel

theorem step78428 : Forces 13 101 10 [1,6,0,8,0,3,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78429 : Forces 13 101 10 [1,6,9,8,0,3,0,4,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78430 : Forces 13 101 10 [1,6,0,8,9,3,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138750 : Forces 13 101 11 [1,6,0,8,0,3,9,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138751 : Forces 13 101 11 [1,6,10,8,0,3,9,4,0,5,0,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step138752 : Forces 13 101 11 [1,6,0,8,10,3,9,4,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step138753 : Forces 13 101 11 [1,6,0,8,0,3,9,4,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138754 : Forces 13 101 11 [1,6,0,8,0,3,9,4,0,5,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78431 : Forces 13 101 10 [1,6,0,8,0,3,9,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step138750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138751⟩, True.intro⟩, step138752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138753⟩, True.intro⟩, step138754⟩, True.intro⟩
  decide +kernel

theorem step78432 : Forces 13 101 10 [1,6,0,8,0,3,0,4,9,5,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138755 : Forces 13 101 11 [1,6,0,8,0,3,0,4,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138756 : Forces 13 101 11 [1,6,10,8,0,3,0,4,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step138757 : Forces 13 101 11 [1,6,0,8,10,3,0,4,0,5,9,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step138758 : Forces 13 101 11 [1,6,0,8,0,3,10,4,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step138759 : Forces 13 101 11 [1,6,0,8,0,3,0,4,10,5,9,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step78433 : Forces 13 101 10 [1,6,0,8,0,3,0,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step138755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138756⟩, True.intro⟩, step138757⟩, True.intro⟩, step138758⟩, True.intro⟩, step138759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37186 : Forces 13 101 9 [1,6,0,8,0,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step78428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78429⟩, True.intro⟩, step78430⟩, True.intro⟩, step78431⟩, True.intro⟩, step78432⟩, True.intro⟩, step78433⟩, True.intro⟩
  decide +kernel

theorem step78434 : Forces 13 101 10 [1,6,0,0,8,3,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step138760 : Forces 13 101 11 [1,6,9,0,8,3,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138761 : Forces 13 101 11 [1,6,9,10,8,3,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138762 : Forces 13 101 11 [1,6,9,0,8,3,10,4,0,5,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a326250312718930a49489041872083902),(151,p 0x3262d45494a068841842082102),(859,p 0x3262d45494a048841842082102),(656,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step138763 : Forces 13 101 11 [1,6,9,0,8,3,0,4,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step138764 : Forces 13 101 11 [1,6,9,0,8,3,0,4,0,5,10,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step78435 : Forces 13 101 10 [1,6,9,0,8,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step138760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138761⟩, True.intro⟩, True.intro⟩, step138762⟩, True.intro⟩, step138763⟩, True.intro⟩, step138764⟩, True.intro⟩
  decide +kernel

theorem step78436 : Forces 13 101 10 [1,6,0,9,8,3,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78437 : Forces 13 101 10 [1,6,0,0,8,3,9,4,0,5,0,2] [] Required := by
  refine priced 10003 [(321,p 0x3262d464c4a0624e312614929344718838c2),(214,p 0x19316a325250292714930f24418820c2),(588,p 0x64c5a8a92940924318818c2),(1230,p 0x316b1218c6)] ?_
  decide +kernel

theorem step78438 : Forces 13 101 10 [1,6,0,0,8,3,0,4,9,5,0,2] [] Required := by
  refine priced 10002 [(667,p 0x3262d4316918b41528e612728d34618830c2),(333,p 0x3262d4316918b41324e610728d24418820c2)] ?_
  decide +kernel

theorem step78439 : Forces 13 101 10 [1,6,0,0,8,3,0,4,0,5,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step37187 : Forces 13 101 9 [1,6,0,0,8,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step78434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78435⟩, step78436⟩, True.intro⟩, True.intro⟩, step78437⟩, True.intro⟩, step78438⟩, True.intro⟩, step78439⟩, True.intro⟩
  decide +kernel

theorem step37188 : Forces 13 101 9 [1,6,0,0,0,3,8,4,0,5,0,2] [] Required := by
  refine priced 10000 [(625,p 0x64c5a8c98940a49c524c45134418820c2),(312,p 0x3262d454a4a04a4e44d24418820c2),(313,p 0x64c5a84a5234924318818c2),(625,p 0x64c5a84a523491c318818c2)] ?_
  decide +kernel

theorem step37189 : Forces 13 101 9 [1,6,0,0,0,3,0,4,8,5,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step78440 : Forces 13 101 10 [1,6,0,0,0,3,0,4,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78441 : Forces 13 101 10 [1,6,9,0,0,3,0,4,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step215870 : Forces 13 101 12 [1,6,0,9,0,3,0,4,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215871 : Forces 13 101 12 [1,6,11,9,0,3,0,4,0,5,8,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step308689 : Forces 13 101 13 [1,6,0,9,11,3,0,4,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step308690 : Forces 13 101 13 [1,6,12,9,11,3,0,4,0,5,8,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc)] ?_
  decide +kernel

theorem step308691 : Forces 13 101 13 [1,6,0,9,11,3,12,4,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step308692 : Forces 13 101 13 [1,6,0,9,11,3,0,4,12,5,8,2] [] Required := by
  refine priced 9996 [(45,p 0xb96730939441c83c618830c2),(128,p 0xb96730839441c834618830c2),(45,p 0xa94730839439c834618830c2),(21,p 0x890730839439c834418820c2),(12,p 0x44839841ca24418820c2),(907,p 0x44839839ca24418820c2),(21,p 0x44839839ca24318818c2),(317,p 0x44839839ca1c318818c2),(66,p 0x2241cc1c318818c2),(140,p 0x1e39cc1c318818c2)] ?_
  decide +kernel

theorem step215872 : Forces 13 101 12 [1,6,0,9,11,3,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step308689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308691⟩, True.intro⟩, step308692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215873 : Forces 13 101 12 [1,6,0,9,0,3,11,4,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step215874 : Forces 13 101 12 [1,6,0,9,0,3,0,4,11,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step138765 : Forces 13 101 11 [1,6,0,9,0,3,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step215870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215871⟩, True.intro⟩, step215872⟩, True.intro⟩, step215873⟩, True.intro⟩, step215874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78442 : Forces 13 101 10 [1,6,0,9,0,3,0,4,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step138765
  decide +kernel

theorem step215875 : Forces 13 101 12 [1,6,0,0,9,3,0,4,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step420295 : Forces 13 101 15 [1,6,11,0,9,3,0,4,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447162 : Forces 13 101 17 [1,6,11,14,9,3,0,4,0,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447163 : Forces 13 101 17 [1,6,11,14,9,3,16,4,0,5,8,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step447164 : Forces 13 101 17 [1,6,11,14,9,3,0,4,16,5,8,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step439386 : Forces 13 101 16 [1,6,11,14,9,3,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step447162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447163⟩, True.intro⟩, step447164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420296 : Forces 13 101 15 [1,6,11,14,9,3,0,4,0,5,8,2] [] Required := by
  refine advance 9 12 ?_ step439386
  decide +kernel

theorem step420297 : Forces 13 101 15 [1,6,11,0,9,3,14,4,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step420298 : Forces 13 101 15 [1,6,11,0,9,3,0,4,14,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step380781 : Forces 13 101 14 [1,6,11,0,9,3,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step420295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420296⟩, True.intro⟩, True.intro⟩, step420297⟩, True.intro⟩, step420298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308693 : Forces 13 101 13 [1,6,11,0,9,3,0,4,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step380781
  decide +kernel

theorem step215876 : Forces 13 101 12 [1,6,11,0,9,3,0,4,0,5,8,2] [] Required := by
  refine advance 4 6 ?_ step308693
  decide +kernel

theorem step420299 : Forces 13 101 15 [1,6,0,11,9,3,0,4,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420300 : Forces 13 101 15 [1,6,14,11,9,3,0,4,0,5,8,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step447165 : Forces 13 101 17 [1,6,0,11,9,3,14,4,0,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447166 : Forces 13 101 17 [1,6,16,11,9,3,14,4,0,5,8,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step447167 : Forces 13 101 17 [1,6,0,11,9,3,14,4,16,5,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step439387 : Forces 13 101 16 [1,6,0,11,9,3,14,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step447165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420301 : Forces 13 101 15 [1,6,0,11,9,3,14,4,0,5,8,2] [] Required := by
  refine advance 9 12 ?_ step439387
  decide +kernel

theorem step420302 : Forces 13 101 15 [1,6,0,11,9,3,0,4,14,5,8,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step380782 : Forces 13 101 14 [1,6,0,11,9,3,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step420299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420301⟩, True.intro⟩, step420302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308694 : Forces 13 101 13 [1,6,0,11,9,3,0,4,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step380782
  decide +kernel

theorem step215877 : Forces 13 101 12 [1,6,0,11,9,3,0,4,0,5,8,2] [] Required := by
  refine advance 4 6 ?_ step308694
  decide +kernel

theorem step215878 : Forces 13 101 12 [1,6,0,0,9,3,11,4,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step215879 : Forces 13 101 12 [1,6,0,0,9,3,0,4,11,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step138766 : Forces 13 101 11 [1,6,0,0,9,3,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step215875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215876⟩, step215877⟩, True.intro⟩, True.intro⟩, step215878⟩, True.intro⟩, step215879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78443 : Forces 13 101 10 [1,6,0,0,9,3,0,4,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step138766
  decide +kernel

theorem step78444 : Forces 13 101 10 [1,6,0,0,0,3,9,4,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step78445 : Forces 13 101 10 [1,6,0,0,0,3,0,4,9,5,8,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37190 : Forces 13 101 9 [1,6,0,0,0,3,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step78440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78441⟩, step78442⟩, step78443⟩, True.intro⟩, step78444⟩, True.intro⟩, step78445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16675 : Forces 13 101 8 [1,6,0,0,0,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step37184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37185⟩, step37186⟩, step37187⟩, True.intro⟩, step37188⟩, True.intro⟩, step37189⟩, True.intro⟩, step37190⟩, True.intro⟩
  decide +kernel

theorem step7696 : Forces 13 101 7 [1,6,0,0,0,3,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step16675
  decide +kernel

theorem step16676 : Forces 13 101 8 [1,0,6,0,0,3,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78446 : Forces 13 101 10 [1,7,6,0,0,3,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78447 : Forces 13 101 10 [1,7,6,9,0,3,0,4,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step138767 : Forces 13 101 11 [1,7,6,0,9,3,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step138768 : Forces 13 101 11 [1,7,6,10,9,3,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step138769 : Forces 13 101 11 [1,7,6,0,9,3,10,4,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step138770 : Forces 13 101 11 [1,7,6,0,9,3,0,4,10,5,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step138771 : Forces 13 101 11 [1,7,6,0,9,3,0,4,0,5,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step78448 : Forces 13 101 10 [1,7,6,0,9,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step138767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138768⟩, True.intro⟩, True.intro⟩, step138769⟩, True.intro⟩, step138770⟩, True.intro⟩, step138771⟩, True.intro⟩
  decide +kernel

theorem step78449 : Forces 13 101 10 [1,7,6,0,0,3,9,4,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step78450 : Forces 13 101 10 [1,7,6,0,0,3,0,4,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step78451 : Forces 13 101 10 [1,7,6,0,0,3,0,4,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step37191 : Forces 13 101 9 [1,7,6,0,0,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step78446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78447⟩, step78448⟩, True.intro⟩, step78449⟩, True.intro⟩, step78450⟩, True.intro⟩, step78451⟩, True.intro⟩
  decide +kernel

theorem step16677 : Forces 13 101 8 [1,7,6,0,0,3,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step37191
  decide +kernel

theorem step16678 : Forces 13 101 8 [1,0,6,7,0,3,0,4,0,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step37192 : Forces 13 101 9 [1,0,6,0,7,3,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step215880 : Forces 13 101 12 [1,8,6,0,7,3,0,4,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step215881 : Forces 13 101 12 [1,8,6,11,7,3,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step215882 : Forces 13 101 12 [1,8,6,0,7,3,11,4,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step215883 : Forces 13 101 12 [1,8,6,0,7,3,0,4,11,5,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step308695 : Forces 13 101 13 [1,8,6,0,7,3,0,4,0,5,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step308696 : Forces 13 101 13 [1,8,6,12,7,3,0,4,0,5,11,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step308697 : Forces 13 101 13 [1,8,6,0,7,3,12,4,0,5,11,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step308698 : Forces 13 101 13 [1,8,6,0,7,3,0,4,12,5,11,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step215884 : Forces 13 101 12 [1,8,6,0,7,3,0,4,0,5,11,2] [] Required := by
  refine splitGap ?_ step308695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308696⟩, True.intro⟩, True.intro⟩, step308697⟩, True.intro⟩, step308698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138772 : Forces 13 101 11 [1,8,6,0,7,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step215880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215881⟩, True.intro⟩, True.intro⟩, step215882⟩, True.intro⟩, step215883⟩, True.intro⟩, step215884⟩, True.intro⟩
  decide +kernel

theorem step78452 : Forces 13 101 10 [1,8,6,0,7,3,0,4,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step138772
  decide +kernel

theorem step37193 : Forces 13 101 9 [1,8,6,0,7,3,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step78452
  decide +kernel

theorem step37194 : Forces 13 101 9 [1,0,6,8,7,3,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37195 : Forces 13 101 9 [1,0,6,0,7,3,8,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37196 : Forces 13 101 9 [1,0,6,0,7,3,0,4,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step37197 : Forces 13 101 9 [1,0,6,0,7,3,0,4,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16679 : Forces 13 101 8 [1,0,6,0,7,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step37192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37193⟩, True.intro⟩, step37194⟩, True.intro⟩, True.intro⟩, step37195⟩, True.intro⟩, step37196⟩, True.intro⟩, step37197⟩, True.intro⟩
  decide +kernel

theorem step16680 : Forces 13 101 8 [1,0,6,0,0,3,7,4,0,5,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step16681 : Forces 13 101 8 [1,0,6,0,0,3,0,4,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step37198 : Forces 13 101 9 [1,0,6,0,0,3,0,4,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step37199 : Forces 13 101 9 [1,8,6,0,0,3,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37200 : Forces 13 101 9 [1,0,6,8,0,3,0,4,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step138773 : Forces 13 101 11 [1,0,6,0,8,3,0,4,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138774 : Forces 13 101 11 [1,10,6,0,8,3,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step138775 : Forces 13 101 11 [1,0,6,10,8,3,0,4,0,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138776 : Forces 13 101 11 [1,0,6,0,8,3,10,4,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step138777 : Forces 13 101 11 [1,0,6,0,8,3,0,4,10,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step78453 : Forces 13 101 10 [1,0,6,0,8,3,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step138773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138774⟩, True.intro⟩, step138775⟩, True.intro⟩, True.intro⟩, step138776⟩, True.intro⟩, step138777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37201 : Forces 13 101 9 [1,0,6,0,8,3,0,4,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step78453
  decide +kernel

theorem step37202 : Forces 13 101 9 [1,0,6,0,0,3,8,4,0,5,7,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step37203 : Forces 13 101 9 [1,0,6,0,0,3,0,4,8,5,7,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step16682 : Forces 13 101 8 [1,0,6,0,0,3,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step37198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37199⟩, True.intro⟩, step37200⟩, step37201⟩, True.intro⟩, step37202⟩, True.intro⟩, step37203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7697 : Forces 13 101 7 [1,0,6,0,0,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step16676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16677⟩, True.intro⟩, step16678⟩, step16679⟩, True.intro⟩, step16680⟩, True.intro⟩, step16681⟩, True.intro⟩, step16682⟩, True.intro⟩
  decide +kernel

theorem step16683 : Forces 13 101 8 [1,0,0,6,0,3,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78454 : Forces 13 101 10 [1,7,0,6,0,3,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78455 : Forces 13 101 10 [1,7,9,6,0,3,0,4,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78456 : Forces 13 101 10 [1,7,0,6,9,3,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78457 : Forces 13 101 10 [1,7,0,6,0,3,9,4,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e292622414834418820c2),(2,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step78458 : Forces 13 101 10 [1,7,0,6,0,3,0,4,9,5,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138778 : Forces 13 101 11 [1,7,0,6,0,3,0,4,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138779 : Forces 13 101 11 [1,7,10,6,0,3,0,4,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step138780 : Forces 13 101 11 [1,7,0,6,10,3,0,4,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step138781 : Forces 13 101 11 [1,7,0,6,0,3,10,4,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step138782 : Forces 13 101 11 [1,7,0,6,0,3,0,4,10,5,9,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step78459 : Forces 13 101 10 [1,7,0,6,0,3,0,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step138778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138779⟩, True.intro⟩, step138780⟩, True.intro⟩, step138781⟩, True.intro⟩, step138782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37204 : Forces 13 101 9 [1,7,0,6,0,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step78454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78455⟩, True.intro⟩, step78456⟩, True.intro⟩, step78457⟩, True.intro⟩, step78458⟩, True.intro⟩, step78459⟩, True.intro⟩
  decide +kernel

theorem step16684 : Forces 13 101 8 [1,7,0,6,0,3,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step37204
  decide +kernel

theorem step16685 : Forces 13 101 8 [1,0,7,6,0,3,0,4,0,5,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step16686 : Forces 13 101 8 [1,0,0,6,7,3,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16687 : Forces 13 101 8 [1,0,0,6,0,3,7,4,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16688 : Forces 13 101 8 [1,0,0,6,0,3,0,4,7,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step37205 : Forces 13 101 9 [1,0,0,6,0,3,0,4,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37206 : Forces 13 101 9 [1,8,0,6,0,3,0,4,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37207 : Forces 13 101 9 [1,0,8,6,0,3,0,4,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step37208 : Forces 13 101 9 [1,0,0,6,8,3,0,4,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step37209 : Forces 13 101 9 [1,0,0,6,0,3,8,4,0,5,7,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step37210 : Forces 13 101 9 [1,0,0,6,0,3,0,4,8,5,7,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step16689 : Forces 13 101 8 [1,0,0,6,0,3,0,4,0,5,7,2] [] Required := by
  refine splitGap ?_ step37205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37206⟩, step37207⟩, True.intro⟩, step37208⟩, True.intro⟩, step37209⟩, True.intro⟩, step37210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7698 : Forces 13 101 7 [1,0,0,6,0,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step16683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16684⟩, step16685⟩, True.intro⟩, step16686⟩, True.intro⟩, step16687⟩, True.intro⟩, step16688⟩, True.intro⟩, step16689⟩, True.intro⟩
  decide +kernel

theorem step16690 : Forces 13 101 8 [1,0,0,0,6,3,0,4,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc20e51e5962882),(1,p 0xc98b51925282641cc1ce51a4922082),(1,p 0x64c5a899294111ce61638e1882)] ?_
  decide +kernel

theorem step138783 : Forces 13 101 11 [1,7,0,0,6,3,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step138784 : Forces 13 101 11 [1,7,10,0,6,3,0,4,0,5,0,2] [] Required := by
  refine priced 10003 [(345,p 0x3262d464c4a0a94730a39488c41862083102),(345,p 0x3262d464c4a0a94730939478c41862083102),(172,p 0xc98b51529282241cc20e51a2106)] ?_
  decide +kernel

theorem step138785 : Forces 13 101 11 [1,7,0,10,6,3,0,4,0,5,0,2] [] Required := by
  refine priced 10005 [(680,p 0x3262d464c4a0a94730939441c83c618830c2),(97,p 0x19316a32625044839839ca34618830c2)] ?_
  decide +kernel

theorem step138786 : Forces 13 101 11 [1,7,0,0,6,3,10,4,0,5,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step138787 : Forces 13 101 11 [1,7,0,0,6,3,0,4,10,5,0,2] [] Required := by
  refine priced 10004 [(732,p 0x3262d4316918b41528e612728f34618830c2),(244,p 0xc98b51120e60e728b1c318818c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step215885 : Forces 13 101 12 [1,7,0,0,6,3,0,4,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step380783 : Forces 13 101 14 [1,7,11,0,6,3,0,4,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380784 : Forces 13 101 14 [1,7,11,13,6,3,0,4,0,5,10,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step380785 : Forces 13 101 14 [1,7,11,0,6,3,13,4,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step380786 : Forces 13 101 14 [1,7,11,0,6,3,0,4,13,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step308699 : Forces 13 101 13 [1,7,11,0,6,3,0,4,0,5,10,2] [] Required := by
  refine splitGap ?_ step380783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380784⟩, True.intro⟩, True.intro⟩, step380785⟩, True.intro⟩, step380786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215886 : Forces 13 101 12 [1,7,11,0,6,3,0,4,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step308699
  decide +kernel

theorem step215887 : Forces 13 101 12 [1,7,0,11,6,3,0,4,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step215888 : Forces 13 101 12 [1,7,0,0,6,3,11,4,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215889 : Forces 13 101 12 [1,7,0,0,6,3,0,4,11,5,10,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138788 : Forces 13 101 11 [1,7,0,0,6,3,0,4,0,5,10,2] [] Required := by
  refine splitGap ?_ step215885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215886⟩, step215887⟩, True.intro⟩, True.intro⟩, step215888⟩, True.intro⟩, step215889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78460 : Forces 13 101 10 [1,7,0,0,6,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step138783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138784⟩, step138785⟩, True.intro⟩, True.intro⟩, step138786⟩, True.intro⟩, step138787⟩, True.intro⟩, step138788⟩, True.intro⟩
  decide +kernel

theorem step37211 : Forces 13 101 9 [1,7,0,0,6,3,0,4,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step78460
  decide +kernel

theorem step16691 : Forces 13 101 8 [1,7,0,0,6,3,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step37211
  decide +kernel

theorem step37212 : Forces 13 101 9 [1,0,7,0,6,3,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step37213 : Forces 13 101 9 [1,8,7,0,6,3,0,4,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step37214 : Forces 13 101 9 [1,0,7,8,6,3,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37215 : Forces 13 101 9 [1,0,7,0,6,3,8,4,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37216 : Forces 13 101 9 [1,0,7,0,6,3,0,4,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step37217 : Forces 13 101 9 [1,0,7,0,6,3,0,4,0,5,8,2] [] Required := by
  refine priced 9999 [(270,p 0xc98941528e61272911c831a3082),(541,p 0xc98941320e610728d1883122082),(405,p 0xa94941120e610728d10830e1882),(1216,p 0xa1082)] ?_
  decide +kernel

theorem step16692 : Forces 13 101 8 [1,0,7,0,6,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step37212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37213⟩, True.intro⟩, step37214⟩, True.intro⟩, True.intro⟩, step37215⟩, True.intro⟩, step37216⟩, True.intro⟩, step37217⟩, True.intro⟩
  decide +kernel

theorem step16693 : Forces 13 101 8 [1,0,0,7,6,3,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16694 : Forces 13 101 8 [1,0,0,0,6,3,7,4,0,5,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8c98940b49c5a4c25252279a3082),(128,p 0x3262d464c4a05a4e2d262269a3082),(45,p 0x3262d464c4a0524e29261e69a3082),(21,p 0xc98b51931281e6922082),(157,p 0xc98b51931281a4922082),(160,p 0xc98b51929281a4922082),(602,p 0xc98b51729281a4922082),(21,p 0xc98b51729281a48e1882),(157,p 0xc98b51729281a38e1882),(20,p 0xc98b51725281a38e1882),(140,p 0x3262d42d291a38e1882),(206,p 0x3262d425291238e1882)] ?_
  decide +kernel

theorem step16695 : Forces 13 101 8 [1,0,0,0,6,3,0,4,7,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682649cc20e51e5962882),(834,p 0xc98b5111ce61638e1882)] ?_
  decide +kernel

theorem step16696 : Forces 13 101 8 [1,0,0,0,6,3,0,4,0,5,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7699 : Forces 13 101 7 [1,0,0,0,6,3,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step16690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16691⟩, step16692⟩, step16693⟩, True.intro⟩, True.intro⟩, step16694⟩, True.intro⟩, step16695⟩, True.intro⟩, step16696⟩, True.intro⟩
  decide +kernel

theorem step7700 : Forces 13 101 7 [1,0,0,0,0,3,6,4,0,5,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step7701 : Forces 13 101 7 [1,0,0,0,0,3,0,4,6,5,0,2] [] Required := by
  refine priced 10000 [(219,p 0xc98b50c5a462d054a398a9a69a3082),(182,p 0xc98b50c5a462d054a39899a69a3082),(219,p 0xc98b50c5a462d054a39899a5922082),(146,p 0x64c5a862d24c839879a4922082),(694,p 0x64c5a862d244739869648e1882)] ?_
  decide +kernel

end Pure13L101
