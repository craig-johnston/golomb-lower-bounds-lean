import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11949 : Forces 13 101 8 [1,3,0,0,0,2,0,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step11950 : Forces 13 101 8 [1,3,7,0,0,2,0,0,0,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step26270 : Forces 13 101 9 [1,3,0,7,0,2,0,0,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26271 : Forces 13 101 9 [1,3,8,7,0,2,0,0,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26272 : Forces 13 101 9 [1,3,0,7,8,2,0,0,0,0,6,5] [] Required := by
  refine priced 9998 [(476,p 0x32cb2992730839441c834618830c2),(476,p 0x32cae992730839439c82c518828c2),(477,p 0xba689e39cc)] ?_
  decide +kernel

theorem step26273 : Forces 13 101 9 [1,3,0,7,0,2,8,0,0,0,6,5] [] Required := by
  refine priced 10002 [(833,p 0x32caa4a0e250622394824418820c2),(834,p 0x32ba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step57571 : Forces 13 101 10 [1,3,0,7,0,2,0,8,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57572 : Forces 13 101 10 [1,3,9,7,0,2,0,8,0,0,6,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step57573 : Forces 13 101 10 [1,3,0,7,9,2,0,8,0,0,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57574 : Forces 13 101 10 [1,3,0,7,0,2,9,8,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57575 : Forces 13 101 10 [1,3,0,7,0,2,0,8,9,0,6,5] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(370,p 0x19314916a41324e61e314824418820c2),(185,p 0xc96a49324e61e314824418820c2)] ?_
  decide +kernel

theorem step109749 : Forces 13 101 11 [1,3,0,7,0,2,0,8,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109750 : Forces 13 101 11 [1,3,10,7,0,2,0,8,0,9,6,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step109751 : Forces 13 101 11 [1,3,0,7,10,2,0,8,0,9,6,5] [] Required := by
  refine priced 9996 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(312,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step109752 : Forces 13 101 11 [1,3,0,7,0,2,10,8,0,9,6,5] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step109753 : Forces 13 101 11 [1,3,0,7,0,2,0,8,10,9,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step57576 : Forces 13 101 10 [1,3,0,7,0,2,0,8,0,9,6,5] [] Required := by
  refine splitGap ?_ step109749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109750⟩, True.intro⟩, step109751⟩, True.intro⟩, step109752⟩, True.intro⟩, step109753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26274 : Forces 13 101 9 [1,3,0,7,0,2,0,8,0,0,6,5] [] Required := by
  refine splitGap ?_ step57571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57572⟩, True.intro⟩, step57573⟩, True.intro⟩, step57574⟩, True.intro⟩, step57575⟩, step57576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26275 : Forces 13 101 9 [1,3,0,7,0,2,0,0,8,0,6,5] [] Required := by
  refine priced 10002 [(208,p 0x32629265528e622394834618830c2),(209,p 0x32629265324e622394834618830c2),(416,p 0x32629255324e61e394824418820c2),(417,p 0x32629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step57577 : Forces 13 101 10 [1,3,0,7,0,2,0,0,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57578 : Forces 13 101 10 [1,3,9,7,0,2,0,0,0,8,6,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step57579 : Forces 13 101 10 [1,3,0,7,9,2,0,0,0,8,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57580 : Forces 13 101 10 [1,3,0,7,0,2,9,0,0,8,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step109754 : Forces 13 101 11 [1,3,0,7,0,2,0,9,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109755 : Forces 13 101 11 [1,3,10,7,0,2,0,9,0,8,6,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step109756 : Forces 13 101 11 [1,3,0,7,10,2,0,9,0,8,6,5] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step109757 : Forces 13 101 11 [1,3,0,7,0,2,10,9,0,8,6,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step109758 : Forces 13 101 11 [1,3,0,7,0,2,0,9,10,8,6,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step57581 : Forces 13 101 10 [1,3,0,7,0,2,0,9,0,8,6,5] [] Required := by
  refine splitGap ?_ step109754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109755⟩, True.intro⟩, step109756⟩, True.intro⟩, step109757⟩, True.intro⟩, step109758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57582 : Forces 13 101 10 [1,3,0,7,0,2,0,0,9,8,6,5] [] Required := by
  refine priced 10005 [(152,p 0x6572ce626414834618830c2),(151,p 0x5d324e622394824418820c2),(1212,p 0x55120e61e314824418820c2),(152,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step26276 : Forces 13 101 9 [1,3,0,7,0,2,0,0,0,8,6,5] [] Required := by
  refine splitGap ?_ step57577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57578⟩, True.intro⟩, step57579⟩, True.intro⟩, step57580⟩, step57581⟩, step57582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11951 : Forces 13 101 8 [1,3,0,7,0,2,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step26270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26271⟩, True.intro⟩, step26272⟩, True.intro⟩, step26273⟩, step26274⟩, step26275⟩, step26276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11952 : Forces 13 101 8 [1,3,0,0,7,2,0,0,0,0,6,5] [] Required := by
  refine priced 10001 [(543,p 0x65965524e612728f34618830c2),(77,p 0x65965324e610728f34618830c2),(543,p 0x6574d120e60e728d1c318818c2),(116,p 0x32aa678e73091c318818c2),(194,p 0x329a278e73091c318818c2),(116,p 0xa5284210)] ?_
  decide +kernel

theorem step11953 : Forces 13 101 8 [1,3,0,0,0,2,7,0,0,0,6,5] [] Required := by
  refine priced 10002 [(952,p 0x65954941c4a0c44f24418820c2),(477,p 0x6574c841c420c3cd24418820c2),(476,p 0xba642103491c318818c2)] ?_
  decide +kernel

theorem step26277 : Forces 13 101 9 [1,3,0,0,0,2,0,7,0,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26278 : Forces 13 101 9 [1,3,8,0,0,2,0,7,0,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step57583 : Forces 13 101 10 [1,3,0,8,0,2,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57584 : Forces 13 101 10 [1,3,9,8,0,2,0,7,0,0,6,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step57585 : Forces 13 101 10 [1,3,0,8,9,2,0,7,0,0,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57586 : Forces 13 101 10 [1,3,0,8,0,2,9,7,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57587 : Forces 13 101 10 [1,3,0,8,0,2,0,7,9,0,6,5] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(370,p 0x19314916a41324e61e314824418820c2),(185,p 0xc96a49324e61e314824418820c2)] ?_
  decide +kernel

theorem step109759 : Forces 13 101 11 [1,3,0,8,0,2,0,7,0,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109760 : Forces 13 101 11 [1,3,10,8,0,2,0,7,0,9,6,5] [] Required := by
  refine priced 10002 [(313,p 0x192d282641cc3462902946),(937,p 0x1525282641cc3462902946),(938,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step109761 : Forces 13 101 11 [1,3,0,8,10,2,0,7,0,9,6,5] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step354506 : Forces 13 101 14 [1,3,0,8,0,2,10,7,0,9,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354507 : Forces 13 101 14 [1,3,13,8,0,2,10,7,0,9,6,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step354508 : Forces 13 101 14 [1,3,0,8,13,2,10,7,0,9,6,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354509 : Forces 13 101 14 [1,3,0,8,0,2,10,7,13,9,6,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264510 : Forces 13 101 13 [1,3,0,8,0,2,10,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step354506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354507⟩, True.intro⟩, step354508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176603 : Forces 13 101 12 [1,3,0,8,0,2,10,7,0,9,6,5] [] Required := by
  refine advance 5 7 ?_ step264510
  decide +kernel

theorem step109762 : Forces 13 101 11 [1,3,0,8,0,2,10,7,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step176603
  decide +kernel

theorem step109763 : Forces 13 101 11 [1,3,0,8,0,2,0,7,10,9,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step57588 : Forces 13 101 10 [1,3,0,8,0,2,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step109759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109760⟩, True.intro⟩, step109761⟩, True.intro⟩, step109762⟩, True.intro⟩, step109763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26279 : Forces 13 101 9 [1,3,0,8,0,2,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step57583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57584⟩, True.intro⟩, step57585⟩, True.intro⟩, step57586⟩, True.intro⟩, step57587⟩, step57588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57589 : Forces 13 101 10 [1,3,0,0,8,2,0,7,0,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step57590 : Forces 13 101 10 [1,3,9,0,8,2,0,7,0,0,6,5] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0a92730939478c41862083102),(769,p 0x5494a439ce),(770,p 0xa52839ce),(769,p 0x5294)] ?_
  decide +kernel

theorem step57591 : Forces 13 101 10 [1,3,0,9,8,2,0,7,0,0,6,5] [] Required := by
  refine priced 10005 [(46,p 0x1964c4a0c98730a39449c844818840c2),(319,p 0x1964c4a0992730939441c834618830c2),(274,p 0x1964c4a0992730839439c82c518828c2),(320,p 0x1964b4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step57592 : Forces 13 101 10 [1,3,0,0,8,2,9,7,0,0,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57593 : Forces 13 101 10 [1,3,0,0,8,2,0,7,9,0,6,5] [] Required := by
  refine priced 10003 [(370,p 0x19314918a41728e612728f34618830c2),(371,p 0x19314918a41528e612728f34618830c2),(370,p 0x64a52478e73091c318818c2)] ?_
  decide +kernel

theorem step264511 : Forces 13 101 13 [1,3,0,0,8,2,0,7,0,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264512 : Forces 13 101 13 [1,3,12,0,8,2,0,7,0,9,6,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step264513 : Forces 13 101 13 [1,3,0,12,8,2,0,7,0,9,6,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step264514 : Forces 13 101 13 [1,3,0,0,8,2,12,7,0,9,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step264515 : Forces 13 101 13 [1,3,0,0,8,2,0,7,12,9,6,5] [] Required := by
  refine priced 10002 [(702,p 0x1528e612728f34618830c2),(175,p 0x1120e60e728d1c318818c2),(351,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step176604 : Forces 13 101 12 [1,3,0,0,8,2,0,7,0,9,6,5] [] Required := by
  refine splitGap ?_ step264511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264512⟩, step264513⟩, True.intro⟩, True.intro⟩, step264514⟩, True.intro⟩, step264515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109764 : Forces 13 101 11 [1,3,0,0,8,2,0,7,0,9,6,5] [] Required := by
  refine advance 10 12 ?_ step176604
  decide +kernel

theorem step57594 : Forces 13 101 10 [1,3,0,0,8,2,0,7,0,9,6,5] [] Required := by
  refine advance 4 6 ?_ step109764
  decide +kernel

theorem step26280 : Forces 13 101 9 [1,3,0,0,8,2,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step57589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57590⟩, step57591⟩, True.intro⟩, True.intro⟩, step57592⟩, True.intro⟩, step57593⟩, step57594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26281 : Forces 13 101 9 [1,3,0,0,0,2,8,7,0,0,6,5] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44f24418820c2),(1,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step26282 : Forces 13 101 9 [1,3,0,0,0,2,0,7,8,0,6,5] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(539,p 0x3262922d482649cc3cd24418820c2),(49,p 0x325a9229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step57595 : Forces 13 101 10 [1,3,0,0,0,2,0,7,0,8,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57596 : Forces 13 101 10 [1,3,9,0,0,2,0,7,0,8,6,5] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0xa92940f1ce61a2108),(714,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step109765 : Forces 13 101 11 [1,3,0,9,0,2,0,7,0,8,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109766 : Forces 13 101 11 [1,3,10,9,0,2,0,7,0,8,6,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step109767 : Forces 13 101 11 [1,3,0,9,10,2,0,7,0,8,6,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step109768 : Forces 13 101 11 [1,3,0,9,0,2,10,7,0,8,6,5] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step109769 : Forces 13 101 11 [1,3,0,9,0,2,0,7,10,8,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step57597 : Forces 13 101 10 [1,3,0,9,0,2,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step109765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109766⟩, True.intro⟩, step109767⟩, True.intro⟩, step109768⟩, True.intro⟩, step109769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57598 : Forces 13 101 10 [1,3,0,0,9,2,0,7,0,8,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57599 : Forces 13 101 10 [1,3,0,0,0,2,9,7,0,8,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57600 : Forces 13 101 10 [1,3,0,0,0,2,0,7,9,8,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26283 : Forces 13 101 9 [1,3,0,0,0,2,0,7,0,8,6,5] [] Required := by
  refine splitGap ?_ step57595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57596⟩, step57597⟩, step57598⟩, True.intro⟩, step57599⟩, True.intro⟩, step57600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11954 : Forces 13 101 8 [1,3,0,0,0,2,0,7,0,0,6,5] [] Required := by
  refine splitGap ?_ step26277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26278⟩, step26279⟩, step26280⟩, True.intro⟩, step26281⟩, True.intro⟩, step26282⟩, step26283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26284 : Forces 13 101 9 [1,3,0,0,0,2,0,0,7,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26285 : Forces 13 101 9 [1,3,8,0,0,2,0,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26286 : Forces 13 101 9 [1,3,0,8,0,2,0,0,7,0,6,5] [] Required := by
  refine priced 10002 [(208,p 0x32629265528e622394834618830c2),(209,p 0x32629265324e622394834618830c2),(416,p 0x32629255324e61e394824418820c2),(417,p 0x32629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step26287 : Forces 13 101 9 [1,3,0,0,8,2,0,0,7,0,6,5] [] Required := by
  refine priced 10003 [(667,p 0x32629265528e612728f34618830c2),(333,p 0x325a924d11ce60e728d1c318818c2),(333,p 0x1729492278e73091c318818c2)] ?_
  decide +kernel

theorem step26288 : Forces 13 101 9 [1,3,0,0,0,2,8,0,7,0,6,5] [] Required := by
  refine priced 10001 [(168,p 0x32629264b41c5a0c4d13c718838c2),(168,p 0x32629254941c4a0c44f24418820c2),(840,p 0x3262924c941c4a0c3cd24418820c2),(169,p 0x325a924c841c420c3cd24318818c2),(252,p 0x5ca52442103c91c318818c2)] ?_
  decide +kernel

theorem step26289 : Forces 13 101 9 [1,3,0,0,0,2,0,8,7,0,6,5] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(539,p 0x3262922d482649cc3cd24418820c2),(49,p 0x325a9229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step26290 : Forces 13 101 9 [1,3,0,0,0,2,0,0,7,8,6,5] [] Required := by
  refine priced 10000 [(270,p 0xca649cc3cd24418820c2),(541,p 0xaa641cc3cd24418820c2),(540,p 0xaa239cc3cd24318818c2),(541,p 0x9a239cc3cd24318818c2),(270,p 0x99e39cc3491c318818c2)] ?_
  decide +kernel

theorem step11955 : Forces 13 101 8 [1,3,0,0,0,2,0,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step26284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26285⟩, step26286⟩, step26287⟩, True.intro⟩, step26288⟩, step26289⟩, True.intro⟩, step26290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26291 : Forces 13 101 9 [1,3,0,0,0,2,0,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26292 : Forces 13 101 9 [1,3,8,0,0,2,0,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step57601 : Forces 13 101 10 [1,3,0,8,0,2,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57602 : Forces 13 101 10 [1,3,9,8,0,2,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step57603 : Forces 13 101 10 [1,3,0,8,9,2,0,0,0,7,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57604 : Forces 13 101 10 [1,3,0,8,0,2,9,0,0,7,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step109770 : Forces 13 101 11 [1,3,0,8,0,2,0,9,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109771 : Forces 13 101 11 [1,3,10,8,0,2,0,9,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step109772 : Forces 13 101 11 [1,3,0,8,10,2,0,9,0,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step406643 : Forces 13 101 15 [1,3,0,8,0,2,10,9,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406644 : Forces 13 101 15 [1,3,14,8,0,2,10,9,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step433272 : Forces 13 101 16 [1,3,0,8,14,2,10,9,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433273 : Forces 13 101 16 [1,3,15,8,14,2,10,9,0,7,6,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step433274 : Forces 13 101 16 [1,3,0,8,14,2,10,9,15,7,6,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step406645 : Forces 13 101 15 [1,3,0,8,14,2,10,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step433272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406646 : Forces 13 101 15 [1,3,0,8,0,2,10,9,14,7,6,5] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step354510 : Forces 13 101 14 [1,3,0,8,0,2,10,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step406643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406644⟩, True.intro⟩, step406645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264516 : Forces 13 101 13 [1,3,0,8,0,2,10,9,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step354510
  decide +kernel

theorem step176605 : Forces 13 101 12 [1,3,0,8,0,2,10,9,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step264516
  decide +kernel

theorem step109773 : Forces 13 101 11 [1,3,0,8,0,2,10,9,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step176605
  decide +kernel

theorem step109774 : Forces 13 101 11 [1,3,0,8,0,2,0,9,10,7,6,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step57605 : Forces 13 101 10 [1,3,0,8,0,2,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step109770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109771⟩, True.intro⟩, step109772⟩, True.intro⟩, step109773⟩, True.intro⟩, step109774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57606 : Forces 13 101 10 [1,3,0,8,0,2,0,0,9,7,6,5] [] Required := by
  refine priced 10005 [(152,p 0x6572ce626414834618830c2),(151,p 0x5d324e622394824418820c2),(1212,p 0x55120e61e314824418820c2),(152,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step26293 : Forces 13 101 9 [1,3,0,8,0,2,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step57601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57602⟩, True.intro⟩, step57603⟩, True.intro⟩, step57604⟩, step57605⟩, step57606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57607 : Forces 13 101 10 [1,3,0,0,8,2,0,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step57608 : Forces 13 101 10 [1,3,9,0,8,2,0,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step57609 : Forces 13 101 10 [1,3,0,9,8,2,0,0,0,7,6,5] [] Required := by
  refine priced 9997 [(392,p 0xcb2992730839441c834618830c2),(392,p 0xcae990730739439c834518828c2),(196,p 0xca6890730739439c82c418820c2),(1961,p 0x9a239ce),(196,p 0x2239ce)] ?_
  decide +kernel

theorem step57610 : Forces 13 101 10 [1,3,0,0,8,2,9,0,0,7,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step264517 : Forces 13 101 13 [1,3,0,0,8,2,0,9,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264518 : Forces 13 101 13 [1,3,12,0,8,2,0,9,0,7,6,5] [] Required := by
  refine priced 2 [(1,p 0x52523c73982108)] ?_
  decide +kernel

theorem step264519 : Forces 13 101 13 [1,3,0,12,8,2,0,9,0,7,6,5] [] Required := by
  refine priced 33 [(2,p 0x64c4a0992730839439c834618830c2),(3,p 0x2e4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step264520 : Forces 13 101 13 [1,3,0,0,8,2,12,9,0,7,6,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step264521 : Forces 13 101 13 [1,3,0,0,8,2,0,9,12,7,6,5] [] Required := by
  refine priced 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step176606 : Forces 13 101 12 [1,3,0,0,8,2,0,9,0,7,6,5] [] Required := by
  refine splitGap ?_ step264517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264518⟩, step264519⟩, True.intro⟩, True.intro⟩, step264520⟩, True.intro⟩, step264521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109775 : Forces 13 101 11 [1,3,0,0,8,2,0,9,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step176606
  decide +kernel

theorem step57611 : Forces 13 101 10 [1,3,0,0,8,2,0,9,0,7,6,5] [] Required := by
  refine advance 4 6 ?_ step109775
  decide +kernel

theorem step57612 : Forces 13 101 10 [1,3,0,0,8,2,0,0,9,7,6,5] [] Required := by
  refine priced 10 [(2,p 0x4d11ce60e728d1c318818c2),(1,p 0x88e738b1c318818c2),(1,p 0x111ce71618c6),(2,p 0x4210)] ?_
  decide +kernel

theorem step26294 : Forces 13 101 9 [1,3,0,0,8,2,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step57607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57608⟩, step57609⟩, True.intro⟩, True.intro⟩, step57610⟩, step57611⟩, step57612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26295 : Forces 13 101 9 [1,3,0,0,0,2,8,0,0,7,6,5] [] Required := by
  refine priced 10001 [(556,p 0x1954941c4a0c44f24418820c2),(277,p 0x194c941c420c3cd24418820c2),(417,p 0x174c841c420c3cd24418820c2),(417,p 0x174c841c420c3cd24318818c2),(277,p 0x1544841c420c3491c318818c2)] ?_
  decide +kernel

theorem step57613 : Forces 13 101 10 [1,3,0,0,0,2,0,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57614 : Forces 13 101 10 [1,3,9,0,0,2,0,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step109776 : Forces 13 101 11 [1,3,0,9,0,2,0,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109777 : Forces 13 101 11 [1,3,10,9,0,2,0,8,0,7,6,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step109778 : Forces 13 101 11 [1,3,0,9,10,2,0,8,0,7,6,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step109779 : Forces 13 101 11 [1,3,0,9,0,2,10,8,0,7,6,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step109780 : Forces 13 101 11 [1,3,0,9,0,2,0,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step57615 : Forces 13 101 10 [1,3,0,9,0,2,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step109776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109777⟩, True.intro⟩, step109778⟩, True.intro⟩, step109779⟩, True.intro⟩, step109780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57616 : Forces 13 101 10 [1,3,0,0,9,2,0,8,0,7,6,5] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57617 : Forces 13 101 10 [1,3,0,0,0,2,9,8,0,7,6,5] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57618 : Forces 13 101 10 [1,3,0,0,0,2,0,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26296 : Forces 13 101 9 [1,3,0,0,0,2,0,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step57613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57614⟩, step57615⟩, step57616⟩, True.intro⟩, step57617⟩, True.intro⟩, step57618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26297 : Forces 13 101 9 [1,3,0,0,0,2,0,0,8,7,6,5] [] Required := by
  refine priced 10000 [(270,p 0xca649cc3cd24418820c2),(541,p 0xaa641cc3cd24418820c2),(540,p 0xaa239cc3cd24318818c2),(541,p 0x9a239cc3cd24318818c2),(270,p 0x99e39cc3491c318818c2)] ?_
  decide +kernel

theorem step11956 : Forces 13 101 8 [1,3,0,0,0,2,0,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step26291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26292⟩, step26293⟩, step26294⟩, True.intro⟩, step26295⟩, step26296⟩, step26297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5123 : Forces 13 101 7 [1,3,0,0,0,2,0,0,0,0,6,5] [] Required := by
  refine splitGap ?_ step11949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11950⟩, step11951⟩, step11952⟩, True.intro⟩, step11953⟩, step11954⟩, step11955⟩, step11956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step553 : Forces 13 101 5 [1,0,3,0,0,2,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc44f1483162882),(1,p 0xcb2cb29a641cc3cd1083122082),(1,p 0x32cb29a688e730d14840e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step554 : Forces 13 101 5 [1,4,3,0,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0x65965965324e62678e41862083102),(488,p 0x6596595d324e62268c41842082102),(366,p 0x6596554d120e61e48841842082102),(122,p 0x196595534483987922106),(487,p 0x196595533c73986922106),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step555 : Forces 13 101 5 [1,0,3,4,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414818a31a3082),(52,p 0x65965965524e622414818a3162082),(769,p 0x32cb2caa990730f1ca4122082),(154,p 0x32cb2caa890730d18a4122082),(154,p 0x32cb29a6890730d18a4122082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step556 : Forces 13 101 5 [1,0,3,0,4,2,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(449,p 0x65965965524e612728d1883162882),(192,p 0x65965955320e610728d1883162882),(128,p 0x6596574d31ce60e728b14830e1882),(769,p 0x6596554d11ce60e728b14830e1882),(129,p 0x196574d120e70e1882),(32,p 0x196574d11ce70e1882),(128,p 0x196554d11ce70e1882),(32,p 0x3262d64d11ce70e1882),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step557 : Forces 13 101 5 [1,0,3,0,0,2,4,0,0,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0x65965964941c4a0c4cf1c831a3082),(488,p 0x6596595c941c4a0c44d1883122082),(366,p 0x6596554c841c420c3c91083122082),(122,p 0x6596554c841c420c3c910830e1882),(487,p 0xcb2caa4a1034910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step558 : Forces 13 101 5 [1,0,3,0,0,2,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc45118831a3082),(345,p 0x65965931282649cc44d1883122082),(344,p 0x65965729282241cc3cd1083122082),(345,p 0x196594c94a0890730d10840e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step559 : Forces 13 101 5 [1,0,3,0,0,2,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(143,p 0x65964c524cae51cc4cf1c831a3082),(290,p 0x65964c524ca649cc4cd18831a3082),(320,p 0x65964c524aa649cc3cd1083122082),(28,p 0x65964c5249a641cc3cd1083122082),(319,p 0x65964c5249a641cc3cb1083122082),(234,p 0x65964b52499e39cc3c910830e1882),(183,p 0x1964a52899e39cc34910830e1882)] ?_
  decide +kernel

theorem step560 : Forces 13 101 5 [1,0,3,0,0,2,0,0,0,4,0,0] [] Required := by
  refine priced 10002 [(244,p 0x659316a32ca649cc4cf1c831a3082),(488,p 0x659316a32ba649cc44d1883122082),(366,p 0x659316a2a9a241cc3c91083122082),(122,p 0x659316a2a9a241cc3c910830e1882),(487,p 0x659316a2a99e39cc34910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step561 : Forces 13 101 5 [1,0,3,0,0,2,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(106,p 0x64c62ccb2ba649cc44d1883162882),(532,p 0x64c62ccb2ba649cc44d1883122082),(213,p 0x64c62ccb2aa649cc3cd1883122082),(213,p 0x64c62ccb29a641cc3cd1883122082),(425,p 0x64c62cca69a239cc34910830e1882),(426,p 0x19318b2e9a278e730d10840e1882)] ?_
  decide +kernel

theorem step1878 : Forces 13 101 6 [1,0,3,0,0,2,0,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

theorem step1879 : Forces 13 101 6 [1,5,3,0,0,2,0,0,0,0,0,4] [] Required := by
  refine priced 10000 [(46,p 0x1965965524e62268c41862083102),(324,p 0x1965965324e62268c41862083102),(324,p 0x1965955324e61e68c41842082102),(93,p 0x1965955120e61a48841842082102),(625,p 0x196554d120e61a48841842082102),(93,p 0x196554cf1ce61a2108),(833,p 0x6554d13c7398314a)] ?_
  decide +kernel

theorem step1880 : Forces 13 101 6 [1,0,3,5,0,2,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(179,p 0x1965965524e62241481ca3162882),(90,p 0x1965955320e61e39481ca3162882),(18,p 0x1965955320e61e314818a3122082),(788,p 0x1965955320e61a314818a3122082),(90,p 0x196594d320e61a314818a3122082),(18,p 0x196554d320e61a314818a3122082),(376,p 0x196534d320e616294814a3122082),(18,p 0x1965345120e616294814a3122082),(143,p 0x64a52839ce),(359,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1881 : Forces 13 101 6 [1,0,3,0,5,2,0,0,0,0,0,4] [] Required := by
  refine priced 10000 [(333,p 0x1965965524e612728f1c831a3082),(667,p 0x196595d320e610728d1883122082),(667,p 0x195d344f1ce60e1882)] ?_
  decide +kernel

theorem step1882 : Forces 13 101 6 [1,0,3,0,0,2,5,0,0,0,0,4] [] Required := by
  refine priced 10001 [(385,p 0x196594c941c4a0c44d1883122082),(769,p 0x196594c941c4a0c3cd1483122082),(384,p 0x196554c841c420c3c910830e1882),(385,p 0x1965544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step1883 : Forces 13 101 6 [1,0,3,0,0,2,0,5,0,0,0,4] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc44d1883162882),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step1884 : Forces 13 101 6 [1,0,3,0,0,2,0,0,5,0,0,4] [] Required := by
  refine priced 10000 [(313,p 0x1964c524ba649cc44d1883122082),(937,p 0x1964c524aa649cc3cd1883122082),(312,p 0x195ca52499e39cc18a50e1882),(313,p 0xc5ac39ce14a50e1882)] ?_
  decide +kernel

theorem step1885 : Forces 13 101 6 [1,0,3,0,0,2,0,0,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0x19316a32aa641cc44d1883122082),(1,p 0x19316a2a9a239cc34910830e1882)] ?_
  decide +kernel

theorem step5124 : Forces 13 101 7 [1,0,3,0,0,2,0,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step5125 : Forces 13 101 7 [1,6,3,0,0,2,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step5126 : Forces 13 101 7 [1,0,3,6,0,2,0,0,0,0,5,4] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step5127 : Forces 13 101 7 [1,0,3,0,6,2,0,0,0,0,5,4] [] Required := by
  refine priced 10001 [(618,p 0x65965524e612728f18831a3082),(28,p 0x6595d120e610728d18830e1882),(169,p 0x6574d120e60e728d14830e1882),(477,p 0x1955344739839ca14840e1882),(281,p 0x194d11ce70e1882)] ?_
  decide +kernel

theorem step5128 : Forces 13 101 7 [1,0,3,0,0,2,6,0,0,0,5,4] [] Required := by
  refine priced 10000 [(83,p 0x65954941c4a0c44d1883122082),(661,p 0x6594c941c4a0c44d1883122082),(82,p 0x6594c941c4a0c44d1083122082),(248,p 0x6594c941c420c3cd1083122082),(83,p 0x6594c941c420c3cb1083122082),(165,p 0x6574c841c420c3c91083122082),(331,p 0x6574c841c420c3c910830e1882),(165,p 0x65344841c420c3c910830e1882)] ?_
  decide +kernel

theorem step5129 : Forces 13 101 7 [1,0,3,0,0,2,0,6,0,0,5,4] [] Required := by
  refine priced 10000 [(345,p 0x65931282649cc44d18831a3082),(517,p 0x6592d282649cc44d1883122082),(172,p 0x65525282241cc34910830e1882),(518,p 0x65325282241cc34910830e1882),(172,p 0x65325281e39cc34910830e1882)] ?_
  decide +kernel

theorem step5130 : Forces 13 101 7 [1,0,3,0,0,2,0,0,6,0,5,4] [] Required := by
  refine priced 10000 [(937,p 0x64c524ba649cc3cd1883122082),(313,p 0x64c5249a649cc3cd1883122082),(625,p 0xa52889e39cc18a50e1882)] ?_
  decide +kernel

theorem step5131 : Forces 13 101 7 [1,0,3,0,0,2,0,0,0,6,5,4] [] Required := by
  refine priced 10002 [(364,p 0x32caa49cc44d1883122082),(91,p 0x32ca241cc44d1883122082),(454,p 0x32aa241cc44d1883122082),(91,p 0x32aa241cc3cd1883122082),(1000,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step1886 : Forces 13 101 6 [1,0,3,0,0,2,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5125⟩, True.intro⟩, step5126⟩, step5127⟩, True.intro⟩, step5128⟩, step5129⟩, step5130⟩, step5131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step562 : Forces 13 101 5 [1,0,3,0,0,2,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step1878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1879⟩, True.intro⟩, step1880⟩, step1881⟩, True.intro⟩, step1882⟩, step1883⟩, step1884⟩, step1885⟩, step1886⟩, True.intro⟩
  decide +kernel

theorem step116 : Forces 13 101 4 [1,0,3,0,0,2,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step554⟩, True.intro⟩, step555⟩, step556⟩, True.intro⟩, step557⟩, step558⟩, step559⟩, step560⟩, step561⟩, step562⟩
  decide +kernel

end Pure13L101
