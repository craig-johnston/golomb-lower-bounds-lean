import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38925 : Forces 13 101 9 [1,4,0,0,0,7,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step81497 : Forces 13 101 10 [1,4,8,0,0,7,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81498 : Forces 13 101 10 [1,4,8,9,0,7,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step142203 : Forces 13 101 11 [1,4,8,0,9,7,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142204 : Forces 13 101 11 [1,4,8,10,9,7,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142205 : Forces 13 101 11 [1,4,8,0,9,7,10,3,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step142206 : Forces 13 101 11 [1,4,8,0,9,7,0,3,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step142207 : Forces 13 101 11 [1,4,8,0,9,7,0,3,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step81499 : Forces 13 101 10 [1,4,8,0,9,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142204⟩, True.intro⟩, True.intro⟩, step142205⟩, True.intro⟩, step142206⟩, True.intro⟩, step142207⟩, True.intro⟩
  decide +kernel

theorem step81500 : Forces 13 101 10 [1,4,8,0,0,7,9,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step81501 : Forces 13 101 10 [1,4,8,0,0,7,0,3,9,6,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step142208 : Forces 13 101 11 [1,4,8,0,0,7,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step142209 : Forces 13 101 11 [1,4,8,10,0,7,0,3,0,6,9,2] [] Required := by
  refine priced 9999 [(588,p 0x1931282641cc3462902946),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step142210 : Forces 13 101 11 [1,4,8,0,10,7,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step142211 : Forces 13 101 11 [1,4,8,0,0,7,10,3,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step142212 : Forces 13 101 11 [1,4,8,0,0,7,0,3,10,6,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step81502 : Forces 13 101 10 [1,4,8,0,0,7,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step142208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142209⟩, step142210⟩, True.intro⟩, step142211⟩, True.intro⟩, step142212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38926 : Forces 13 101 9 [1,4,8,0,0,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81498⟩, step81499⟩, True.intro⟩, step81500⟩, True.intro⟩, step81501⟩, True.intro⟩, step81502⟩, True.intro⟩
  decide +kernel

theorem step81503 : Forces 13 101 10 [1,4,0,8,0,7,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81504 : Forces 13 101 10 [1,4,9,8,0,7,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step142213 : Forces 13 101 11 [1,4,0,8,9,7,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142214 : Forces 13 101 11 [1,4,10,8,9,7,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142215 : Forces 13 101 11 [1,4,0,8,9,7,10,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step142216 : Forces 13 101 11 [1,4,0,8,9,7,0,3,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step142217 : Forces 13 101 11 [1,4,0,8,9,7,0,3,0,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step81505 : Forces 13 101 10 [1,4,0,8,9,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142215⟩, True.intro⟩, step142216⟩, True.intro⟩, step142217⟩, True.intro⟩
  decide +kernel

theorem step142218 : Forces 13 101 11 [1,4,0,8,0,7,9,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142219 : Forces 13 101 11 [1,4,10,8,0,7,9,3,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0x19316a32525029271293111ca40a51852882942),(833,p 0x19316a2a4a5025271a2948),(833,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step142220 : Forces 13 101 11 [1,4,0,8,10,7,9,3,0,6,0,2] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step142221 : Forces 13 101 11 [1,4,0,8,0,7,9,3,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step142222 : Forces 13 101 11 [1,4,0,8,0,7,9,3,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81506 : Forces 13 101 10 [1,4,0,8,0,7,9,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142219⟩, True.intro⟩, step142220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142221⟩, True.intro⟩, step142222⟩, True.intro⟩
  decide +kernel

theorem step81507 : Forces 13 101 10 [1,4,0,8,0,7,0,3,9,6,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step142223 : Forces 13 101 11 [1,4,0,8,0,7,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142224 : Forces 13 101 11 [1,4,10,8,0,7,0,3,0,6,9,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step142225 : Forces 13 101 11 [1,4,0,8,10,7,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step142226 : Forces 13 101 11 [1,4,0,8,0,7,10,3,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step142227 : Forces 13 101 11 [1,4,0,8,0,7,0,3,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81508 : Forces 13 101 10 [1,4,0,8,0,7,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step142223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142224⟩, True.intro⟩, step142225⟩, True.intro⟩, step142226⟩, True.intro⟩, step142227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38927 : Forces 13 101 9 [1,4,0,8,0,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81504⟩, True.intro⟩, step81505⟩, True.intro⟩, step81506⟩, True.intro⟩, step81507⟩, True.intro⟩, step81508⟩, True.intro⟩
  decide +kernel

theorem step81509 : Forces 13 101 10 [1,4,0,0,8,7,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step142228 : Forces 13 101 11 [1,4,9,0,8,7,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step142229 : Forces 13 101 11 [1,4,9,10,8,7,0,3,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step142230 : Forces 13 101 11 [1,4,9,0,8,7,10,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step142231 : Forces 13 101 11 [1,4,9,0,8,7,0,3,10,6,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step220140 : Forces 13 101 12 [1,4,9,0,8,7,0,3,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step220141 : Forces 13 101 12 [1,4,9,11,8,7,0,3,0,6,10,2] [] Required := by
  refine priced 10001 [(909,p 0x64c4a0992730839439c8),(455,p 0x1325282241cc)] ?_
  decide +kernel

theorem step220142 : Forces 13 101 12 [1,4,9,0,8,7,11,3,0,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step220143 : Forces 13 101 12 [1,4,9,0,8,7,0,3,11,6,10,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step142232 : Forces 13 101 11 [1,4,9,0,8,7,0,3,0,6,10,2] [] Required := by
  refine splitGap ?_ step220140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220141⟩, True.intro⟩, True.intro⟩, step220142⟩, True.intro⟩, step220143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81510 : Forces 13 101 10 [1,4,9,0,8,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142229⟩, True.intro⟩, True.intro⟩, step142230⟩, True.intro⟩, step142231⟩, True.intro⟩, step142232⟩, True.intro⟩
  decide +kernel

theorem step142233 : Forces 13 101 11 [1,4,0,9,8,7,0,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142234 : Forces 13 101 11 [1,4,10,9,8,7,0,3,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step142235 : Forces 13 101 11 [1,4,0,9,8,7,10,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step142236 : Forces 13 101 11 [1,4,0,9,8,7,0,3,10,6,0,2] [] Required := by
  refine priced 10001 [(143,p 0x19316a18b48c5a0c94730a39441c834518828c2),(857,p 0xc98b50c5a462d054939841ca34518828c2)] ?_
  decide +kernel

theorem step220144 : Forces 13 101 12 [1,4,0,9,8,7,0,3,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step220145 : Forces 13 101 12 [1,4,11,9,8,7,0,3,0,6,10,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step220146 : Forces 13 101 12 [1,4,0,9,8,7,11,3,0,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step220147 : Forces 13 101 12 [1,4,0,9,8,7,0,3,11,6,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step142237 : Forces 13 101 11 [1,4,0,9,8,7,0,3,0,6,10,2] [] Required := by
  refine splitGap ?_ step220144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220146⟩, True.intro⟩, step220147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81511 : Forces 13 101 10 [1,4,0,9,8,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142235⟩, True.intro⟩, step142236⟩, True.intro⟩, step142237⟩, True.intro⟩
  decide +kernel

theorem step81512 : Forces 13 101 10 [1,4,0,0,8,7,9,3,0,6,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step81513 : Forces 13 101 10 [1,4,0,0,8,7,0,3,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step81514 : Forces 13 101 10 [1,4,0,0,8,7,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step38928 : Forces 13 101 9 [1,4,0,0,8,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81510⟩, step81511⟩, True.intro⟩, True.intro⟩, step81512⟩, True.intro⟩, step81513⟩, True.intro⟩, step81514⟩, True.intro⟩
  decide +kernel

theorem step81515 : Forces 13 101 10 [1,4,0,0,0,7,8,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step81516 : Forces 13 101 10 [1,4,9,0,0,7,8,3,0,6,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step142238 : Forces 13 101 11 [1,4,0,9,0,7,8,3,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step142239 : Forces 13 101 11 [1,4,10,9,0,7,8,3,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step142240 : Forces 13 101 11 [1,4,0,9,10,7,8,3,0,6,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step142241 : Forces 13 101 11 [1,4,0,9,0,7,8,3,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step142242 : Forces 13 101 11 [1,4,0,9,0,7,8,3,0,6,10,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step81517 : Forces 13 101 10 [1,4,0,9,0,7,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step142238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142239⟩, True.intro⟩, step142240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142241⟩, True.intro⟩, step142242⟩, True.intro⟩
  decide +kernel

theorem step81518 : Forces 13 101 10 [1,4,0,0,9,7,8,3,0,6,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94940d24318818c2)] ?_
  decide +kernel

theorem step81519 : Forces 13 101 10 [1,4,0,0,0,7,8,3,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step81520 : Forces 13 101 10 [1,4,0,0,0,7,8,3,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38929 : Forces 13 101 9 [1,4,0,0,0,7,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81516⟩, step81517⟩, step81518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81519⟩, True.intro⟩, step81520⟩, True.intro⟩
  decide +kernel

theorem step38930 : Forces 13 101 9 [1,4,0,0,0,7,0,3,8,6,0,2] [] Required := by
  refine priced 10001 [(104,p 0x64c5a862d231682a51cc4cd34518828c2),(313,p 0x64c5a862d231682a49cc44d34518828c2),(104,p 0x64c5a862d231682a49cc44d2c418820c2),(729,p 0x64c5a862d231682649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step81521 : Forces 13 101 10 [1,4,0,0,0,7,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step81522 : Forces 13 101 10 [1,4,9,0,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step220148 : Forces 13 101 12 [1,4,0,9,0,7,0,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220149 : Forces 13 101 12 [1,4,11,9,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step313353 : Forces 13 101 13 [1,4,0,9,11,7,0,3,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313354 : Forces 13 101 13 [1,4,12,9,11,7,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step384033 : Forces 13 101 14 [1,4,0,9,11,7,12,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step384034 : Forces 13 101 14 [1,4,13,9,11,7,12,3,0,6,8,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step384035 : Forces 13 101 14 [1,4,0,9,11,7,12,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step313355 : Forces 13 101 13 [1,4,0,9,11,7,12,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step384033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313356 : Forces 13 101 13 [1,4,0,9,11,7,0,3,12,6,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step220150 : Forces 13 101 12 [1,4,0,9,11,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step313353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313355⟩, True.intro⟩, step313356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220151 : Forces 13 101 12 [1,4,0,9,0,7,11,3,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step220152 : Forces 13 101 12 [1,4,0,9,0,7,0,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step142243 : Forces 13 101 11 [1,4,0,9,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step220148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220149⟩, True.intro⟩, step220150⟩, True.intro⟩, step220151⟩, True.intro⟩, step220152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81523 : Forces 13 101 10 [1,4,0,9,0,7,0,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step142243
  decide +kernel

theorem step81524 : Forces 13 101 10 [1,4,0,0,9,7,0,3,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step81525 : Forces 13 101 10 [1,4,0,0,0,7,9,3,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step81526 : Forces 13 101 10 [1,4,0,0,0,7,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step38931 : Forces 13 101 9 [1,4,0,0,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step81521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81522⟩, step81523⟩, step81524⟩, True.intro⟩, step81525⟩, True.intro⟩, step81526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17454 : Forces 13 101 8 [1,4,0,0,0,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step38925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38926⟩, step38927⟩, step38928⟩, True.intro⟩, step38929⟩, True.intro⟩, step38930⟩, True.intro⟩, step38931⟩, True.intro⟩
  decide +kernel

theorem step38932 : Forces 13 101 9 [1,4,0,0,0,0,7,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step81527 : Forces 13 101 10 [1,4,8,0,0,0,7,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step81528 : Forces 13 101 10 [1,4,8,9,0,0,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step220153 : Forces 13 101 12 [1,4,8,0,9,0,7,3,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step220154 : Forces 13 101 12 [1,4,8,11,9,0,7,3,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220155 : Forces 13 101 12 [1,4,8,0,9,11,7,3,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step220156 : Forces 13 101 12 [1,4,8,0,9,0,7,3,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step220157 : Forces 13 101 12 [1,4,8,0,9,0,7,3,0,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step142244 : Forces 13 101 11 [1,4,8,0,9,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step220153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220154⟩, True.intro⟩, step220155⟩, True.intro⟩, True.intro⟩, step220156⟩, True.intro⟩, step220157⟩, True.intro⟩
  decide +kernel

theorem step81529 : Forces 13 101 10 [1,4,8,0,9,0,7,3,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step142244
  decide +kernel

theorem step81530 : Forces 13 101 10 [1,4,8,0,0,9,7,3,0,6,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step81531 : Forces 13 101 10 [1,4,8,0,0,0,7,3,9,6,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step81532 : Forces 13 101 10 [1,4,8,0,0,0,7,3,0,6,9,2] [] Required := by
  refine priced 9997 [(357,p 0xc98940c49caa278a41852082902),(357,p 0xc98940c49c9a278a41852082902),(357,p 0x94a47962108),(2500,p 0x6962108)] ?_
  decide +kernel

theorem step38933 : Forces 13 101 9 [1,4,8,0,0,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81528⟩, step81529⟩, step81530⟩, True.intro⟩, True.intro⟩, step81531⟩, True.intro⟩, step81532⟩, True.intro⟩
  decide +kernel

theorem step81533 : Forces 13 101 10 [1,4,0,8,0,0,7,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81534 : Forces 13 101 10 [1,4,9,8,0,0,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step220158 : Forces 13 101 12 [1,4,0,8,9,0,7,3,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220159 : Forces 13 101 12 [1,4,11,8,9,0,7,3,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220160 : Forces 13 101 12 [1,4,0,8,9,11,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step220161 : Forces 13 101 12 [1,4,0,8,9,0,7,3,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step220162 : Forces 13 101 12 [1,4,0,8,9,0,7,3,0,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142245 : Forces 13 101 11 [1,4,0,8,9,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step220158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220159⟩, True.intro⟩, True.intro⟩, step220160⟩, True.intro⟩, True.intro⟩, step220161⟩, True.intro⟩, step220162⟩, True.intro⟩
  decide +kernel

theorem step81535 : Forces 13 101 10 [1,4,0,8,9,0,7,3,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step142245
  decide +kernel

theorem step220163 : Forces 13 101 12 [1,4,0,8,0,9,7,3,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step220164 : Forces 13 101 12 [1,4,11,8,0,9,7,3,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step220165 : Forces 13 101 12 [1,4,0,8,11,9,7,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step220166 : Forces 13 101 12 [1,4,0,8,0,9,7,3,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step220167 : Forces 13 101 12 [1,4,0,8,0,9,7,3,0,6,11,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step142246 : Forces 13 101 11 [1,4,0,8,0,9,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step220163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220164⟩, True.intro⟩, step220165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220166⟩, True.intro⟩, step220167⟩, True.intro⟩
  decide +kernel

theorem step81536 : Forces 13 101 10 [1,4,0,8,0,9,7,3,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step142246
  decide +kernel

theorem step81537 : Forces 13 101 10 [1,4,0,8,0,0,7,3,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step313357 : Forces 13 101 13 [1,4,0,8,0,0,7,3,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313358 : Forces 13 101 13 [1,4,12,8,0,0,7,3,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step384036 : Forces 13 101 14 [1,4,0,8,12,0,7,3,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384037 : Forces 13 101 14 [1,4,13,8,12,0,7,3,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384038 : Forces 13 101 14 [1,4,0,8,12,13,7,3,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384039 : Forces 13 101 14 [1,4,0,8,12,0,7,3,13,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step313359 : Forces 13 101 13 [1,4,0,8,12,0,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step384036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384037⟩, True.intro⟩, True.intro⟩, step384038⟩, True.intro⟩, True.intro⟩, step384039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384040 : Forces 13 101 14 [1,4,0,8,0,12,7,3,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384041 : Forces 13 101 14 [1,4,13,8,0,12,7,3,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421951 : Forces 13 101 15 [1,4,0,8,13,12,7,3,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421952 : Forces 13 101 15 [1,4,14,8,13,12,7,3,0,6,9,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step421953 : Forces 13 101 15 [1,4,0,8,13,12,7,3,14,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384042 : Forces 13 101 14 [1,4,0,8,13,12,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step421951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384043 : Forces 13 101 14 [1,4,0,8,0,12,7,3,13,6,9,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step313360 : Forces 13 101 13 [1,4,0,8,0,12,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step384040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384041⟩, True.intro⟩, step384042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313361 : Forces 13 101 13 [1,4,0,8,0,0,7,3,12,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220168 : Forces 13 101 12 [1,4,0,8,0,0,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step313357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313358⟩, True.intro⟩, step313359⟩, step313360⟩, True.intro⟩, True.intro⟩, step313361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142247 : Forces 13 101 11 [1,4,0,8,0,0,7,3,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step220168
  decide +kernel

theorem step81538 : Forces 13 101 10 [1,4,0,8,0,0,7,3,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step142247
  decide +kernel

theorem step38934 : Forces 13 101 9 [1,4,0,8,0,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81534⟩, True.intro⟩, step81535⟩, step81536⟩, True.intro⟩, True.intro⟩, step81537⟩, True.intro⟩, step81538⟩, True.intro⟩
  decide +kernel

theorem step81539 : Forces 13 101 10 [1,4,0,0,8,0,7,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220169 : Forces 13 101 12 [1,4,9,0,8,0,7,3,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step220170 : Forces 13 101 12 [1,4,9,11,8,0,7,3,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220171 : Forces 13 101 12 [1,4,9,0,8,11,7,3,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step220172 : Forces 13 101 12 [1,4,9,0,8,0,7,3,11,6,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step220173 : Forces 13 101 12 [1,4,9,0,8,0,7,3,0,6,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step142248 : Forces 13 101 11 [1,4,9,0,8,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step220169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step220170⟩, True.intro⟩, step220171⟩, True.intro⟩, True.intro⟩, step220172⟩, True.intro⟩, step220173⟩, True.intro⟩
  decide +kernel

theorem step81540 : Forces 13 101 10 [1,4,9,0,8,0,7,3,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step142248
  decide +kernel

theorem step220174 : Forces 13 101 12 [1,4,0,9,8,0,7,3,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step220175 : Forces 13 101 12 [1,4,11,9,8,0,7,3,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step220176 : Forces 13 101 12 [1,4,0,9,8,11,7,3,0,6,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step220177 : Forces 13 101 12 [1,4,0,9,8,0,7,3,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step220178 : Forces 13 101 12 [1,4,0,9,8,0,7,3,0,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step142249 : Forces 13 101 11 [1,4,0,9,8,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step220174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220175⟩, True.intro⟩, True.intro⟩, step220176⟩, True.intro⟩, True.intro⟩, step220177⟩, True.intro⟩, step220178⟩, True.intro⟩
  decide +kernel

theorem step81541 : Forces 13 101 10 [1,4,0,9,8,0,7,3,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step142249
  decide +kernel

theorem step220179 : Forces 13 101 12 [1,4,0,0,8,9,7,3,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step220180 : Forces 13 101 12 [1,4,11,0,8,9,7,3,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step220181 : Forces 13 101 12 [1,4,0,11,8,9,7,3,0,6,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step220182 : Forces 13 101 12 [1,4,0,0,8,9,7,3,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step220183 : Forces 13 101 12 [1,4,0,0,8,9,7,3,0,6,11,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step142250 : Forces 13 101 11 [1,4,0,0,8,9,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step220179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220180⟩, step220181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220182⟩, True.intro⟩, step220183⟩, True.intro⟩
  decide +kernel

theorem step81542 : Forces 13 101 10 [1,4,0,0,8,9,7,3,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step142250
  decide +kernel

theorem step81543 : Forces 13 101 10 [1,4,0,0,8,0,7,3,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step313362 : Forces 13 101 13 [1,4,0,0,8,0,7,3,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313363 : Forces 13 101 13 [1,4,12,0,8,0,7,3,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step384044 : Forces 13 101 14 [1,4,0,12,8,0,7,3,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384045 : Forces 13 101 14 [1,4,13,12,8,0,7,3,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384046 : Forces 13 101 14 [1,4,0,12,8,13,7,3,0,6,9,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384047 : Forces 13 101 14 [1,4,0,12,8,0,7,3,13,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step313364 : Forces 13 101 13 [1,4,0,12,8,0,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step384044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384045⟩, True.intro⟩, True.intro⟩, step384046⟩, True.intro⟩, True.intro⟩, step384047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384048 : Forces 13 101 14 [1,4,0,0,8,12,7,3,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step384049 : Forces 13 101 14 [1,4,13,0,8,12,7,3,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421954 : Forces 13 101 15 [1,4,0,13,8,12,7,3,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421955 : Forces 13 101 15 [1,4,14,13,8,12,7,3,0,6,9,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step421956 : Forces 13 101 15 [1,4,0,13,8,12,7,3,14,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384050 : Forces 13 101 14 [1,4,0,13,8,12,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step421954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384051 : Forces 13 101 14 [1,4,0,0,8,12,7,3,13,6,9,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step313365 : Forces 13 101 13 [1,4,0,0,8,12,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step384048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384049⟩, step384050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313366 : Forces 13 101 13 [1,4,0,0,8,0,7,3,12,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220184 : Forces 13 101 12 [1,4,0,0,8,0,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step313362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313363⟩, step313364⟩, True.intro⟩, step313365⟩, True.intro⟩, True.intro⟩, step313366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142251 : Forces 13 101 11 [1,4,0,0,8,0,7,3,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step220184
  decide +kernel

theorem step81544 : Forces 13 101 10 [1,4,0,0,8,0,7,3,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step142251
  decide +kernel

theorem step38935 : Forces 13 101 9 [1,4,0,0,8,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81540⟩, step81541⟩, True.intro⟩, step81542⟩, True.intro⟩, True.intro⟩, step81543⟩, True.intro⟩, step81544⟩, True.intro⟩
  decide +kernel

theorem step81545 : Forces 13 101 10 [1,4,0,0,0,8,7,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step81546 : Forces 13 101 10 [1,4,9,0,0,8,7,3,0,6,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step220185 : Forces 13 101 12 [1,4,0,9,0,8,7,3,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step220186 : Forces 13 101 12 [1,4,11,9,0,8,7,3,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step220187 : Forces 13 101 12 [1,4,0,9,11,8,7,3,0,6,0,2] [] Required := by
  refine priced 10005 [(455,p 0x64c5a8c98940a49c524c34518828c2),(909,p 0x3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step220188 : Forces 13 101 12 [1,4,0,9,0,8,7,3,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step313367 : Forces 13 101 13 [1,4,0,9,0,8,7,3,0,6,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313368 : Forces 13 101 13 [1,4,12,9,0,8,7,3,0,6,11,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step421957 : Forces 13 101 15 [1,4,0,9,12,8,7,3,0,6,11,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421958 : Forces 13 101 15 [1,4,14,9,12,8,7,3,0,6,11,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421959 : Forces 13 101 15 [1,4,0,9,12,8,7,3,14,6,11,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384052 : Forces 13 101 14 [1,4,0,9,12,8,7,3,0,6,11,2] [] Required := by
  refine splitGap ?_ step421957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313369 : Forces 13 101 13 [1,4,0,9,12,8,7,3,0,6,11,2] [] Required := by
  refine advance 10 12 ?_ step384052
  decide +kernel

theorem step313370 : Forces 13 101 13 [1,4,0,9,0,8,7,3,12,6,11,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step220189 : Forces 13 101 12 [1,4,0,9,0,8,7,3,0,6,11,2] [] Required := by
  refine splitGap ?_ step313367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313368⟩, True.intro⟩, step313369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142252 : Forces 13 101 11 [1,4,0,9,0,8,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step220185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220186⟩, True.intro⟩, step220187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220188⟩, True.intro⟩, step220189⟩, True.intro⟩
  decide +kernel

theorem step81547 : Forces 13 101 10 [1,4,0,9,0,8,7,3,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step142252
  decide +kernel

theorem step81548 : Forces 13 101 10 [1,4,0,0,9,8,7,3,0,6,0,2] [] Required := by
  refine priced 10001 [(588,p 0xc98b515292812938d24418820c2),(1177,p 0xc98b515292812938d24318818c2),(588,p 0x64c5a8992940b1c318818c2),(588,p 0xb5ac2108)] ?_
  decide +kernel

theorem step81549 : Forces 13 101 10 [1,4,0,0,0,8,7,3,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step81550 : Forces 13 101 10 [1,4,0,0,0,8,7,3,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step38936 : Forces 13 101 9 [1,4,0,0,0,8,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step81545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81546⟩, step81547⟩, step81548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81549⟩, True.intro⟩, step81550⟩, True.intro⟩
  decide +kernel

theorem step38937 : Forces 13 101 9 [1,4,0,0,0,0,7,3,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step38938 : Forces 13 101 9 [1,4,0,0,0,0,7,3,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17455 : Forces 13 101 8 [1,4,0,0,0,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step38932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38933⟩, step38934⟩, step38935⟩, step38936⟩, True.intro⟩, True.intro⟩, step38937⟩, True.intro⟩, step38938⟩, True.intro⟩
  decide +kernel

theorem step17456 : Forces 13 101 8 [1,4,0,0,0,0,0,3,7,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a462d055544d34518828c2)] ?_
  decide +kernel

end Pure13L101
