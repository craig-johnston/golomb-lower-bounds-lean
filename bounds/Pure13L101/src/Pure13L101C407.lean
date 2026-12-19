import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12654 : Forces 13 101 8 [1,3,0,0,0,6,0,2,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step12655 : Forces 13 101 8 [1,3,7,0,0,6,0,2,0,0,0,5] [] Required := by
  refine priced 10000 [(588,p 0xcb2c98941524e62268c41862083102),(588,p 0xcb2a94941120e61a48841842082102),(589,p 0xcaa992941120e61a2108),(588,p 0x64a528294a)] ?_
  decide +kernel

theorem step12656 : Forces 13 101 8 [1,3,0,7,0,6,0,2,0,0,0,5] [] Required := by
  refine priced 10002 [(463,p 0xcb2c98941728e622414834618830c2),(463,p 0xcb2b94941320e61e314824418820c2),(93,p 0xcb2b94941120e61e314824418820c2),(92,p 0xcb2b94941120e61a314824418820c2),(93,p 0xcb2a92941120e61a314824418820c2),(185,p 0x2e5294)] ?_
  decide +kernel

theorem step12657 : Forces 13 101 8 [1,3,0,0,7,6,0,2,0,0,0,5] [] Required := by
  refine priced 9997 [(714,p 0xcb2c98941728e612729134618830c2),(1429,p 0x5ca52818c6)] ?_
  decide +kernel

theorem step12658 : Forces 13 101 8 [1,3,0,0,0,6,7,2,0,0,0,5] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step12659 : Forces 13 101 8 [1,3,0,0,0,6,0,2,7,0,0,5] [] Required := by
  refine priced 8 [(1,p 0xcb262922d482649cc44d34418820c2)] ?_
  decide +kernel

theorem step27680 : Forces 13 101 9 [1,3,0,0,0,6,0,2,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27681 : Forces 13 101 9 [1,3,8,0,0,6,0,2,0,7,0,5] [] Required := by
  refine priced 10001 [(588,p 0x64c5a8c98941524e62268c41852082902),(785,p 0x64c5a8a94941120e61e58841842082102),(196,p 0x64c5a8992941120e61a2108)] ?_
  decide +kernel

theorem step27682 : Forces 13 101 9 [1,3,0,8,0,6,0,2,0,7,0,5] [] Required := by
  refine priced 10002 [(606,p 0x64c5a8c98941728e622414834618830c2),(152,p 0x64c5a8b94941320e61a314824418820c2),(303,p 0x64c5a8a94941120e61a294824418820c2),(151,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step27683 : Forces 13 101 9 [1,3,0,0,8,6,0,2,0,7,0,5] [] Required := by
  refine priced 10001 [(130,p 0x64c5a8c98941728e612729134618830c2),(65,p 0x64c5a8c98941524e610729134618830c2),(130,p 0x64c5a8c98941524e610728f34618830c2),(454,p 0x64c5a8c98941524e610728d34518828c2),(520,p 0x3262d44c94a0890730b1c318818c2)] ?_
  decide +kernel

theorem step27684 : Forces 13 101 9 [1,3,0,0,0,6,8,2,0,7,0,5] [] Required := by
  refine priced 10002 [(435,p 0x64c5a8c98940b49c524c45134618830c2),(217,p 0x64c5a8b94940a49c4a4c44d24418820c2),(290,p 0x3262d454a4a04a4e34b24418820c2),(580,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step27685 : Forces 13 101 9 [1,3,0,0,0,6,0,2,8,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59581 : Forces 13 101 10 [1,3,0,0,0,6,0,2,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59582 : Forces 13 101 10 [1,3,9,0,0,6,0,2,0,7,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step59583 : Forces 13 101 10 [1,3,0,9,0,6,0,2,0,7,8,5] [] Required := by
  refine priced 102 [(5,p 0xc98941728e622414834618830c2),(3,p 0xb96941320e622314824418820c2),(2,p 0xb94941120e61a314824418820c2),(2,p 0xa92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step59584 : Forces 13 101 10 [1,3,0,0,9,6,0,2,0,7,8,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step59585 : Forces 13 101 10 [1,3,0,0,0,6,9,2,0,7,8,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step59586 : Forces 13 101 10 [1,3,0,0,0,6,0,2,9,7,8,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27686 : Forces 13 101 9 [1,3,0,0,0,6,0,2,0,7,8,5] [] Required := by
  refine splitGap ?_ step59581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59582⟩, step59583⟩, step59584⟩, True.intro⟩, step59585⟩, True.intro⟩, step59586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12660 : Forces 13 101 8 [1,3,0,0,0,6,0,2,0,7,0,5] [] Required := by
  refine splitGap ?_ step27680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27681⟩, step27682⟩, step27683⟩, True.intro⟩, step27684⟩, True.intro⟩, step27685⟩, True.intro⟩, step27686⟩, True.intro⟩
  decide +kernel

theorem step27687 : Forces 13 101 9 [1,3,0,0,0,6,0,2,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27688 : Forces 13 101 9 [1,3,8,0,0,6,0,2,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step27689 : Forces 13 101 9 [1,3,0,8,0,6,0,2,0,0,7,5] [] Required := by
  refine priced 10004 [(556,p 0x32c98941728e622414834618830c2),(555,p 0x32a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step59587 : Forces 13 101 10 [1,3,0,0,8,6,0,2,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step59588 : Forces 13 101 10 [1,3,9,0,8,6,0,2,0,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step59589 : Forces 13 101 10 [1,3,0,9,8,6,0,2,0,0,7,5] [] Required := by
  refine priced 9998 [(385,p 0x1964c4a0b94730939441c834618830c2),(256,p 0x1964c4a0992730839441c834618830c2),(256,p 0x1964b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step59590 : Forces 13 101 10 [1,3,0,0,8,6,9,2,0,0,7,5] [] Required := by
  refine priced 9999 [(833,p 0xcb26250252712930f2c518828c2),(834,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step59591 : Forces 13 101 10 [1,3,0,0,8,6,0,2,9,0,7,5] [] Required := by
  refine priced 21 [(1,p 0x19314918a41728e612728f34618830c2),(1,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step112025 : Forces 13 101 11 [1,3,0,0,8,6,0,2,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112026 : Forces 13 101 11 [1,3,10,0,8,6,0,2,0,9,7,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112027 : Forces 13 101 11 [1,3,0,10,8,6,0,2,0,9,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112028 : Forces 13 101 11 [1,3,0,0,8,6,10,2,0,9,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112029 : Forces 13 101 11 [1,3,0,0,8,6,0,2,10,9,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59592 : Forces 13 101 10 [1,3,0,0,8,6,0,2,0,9,7,5] [] Required := by
  refine splitGap ?_ step112025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112026⟩, step112027⟩, True.intro⟩, True.intro⟩, step112028⟩, True.intro⟩, step112029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27690 : Forces 13 101 9 [1,3,0,0,8,6,0,2,0,0,7,5] [] Required := by
  refine splitGap ?_ step59587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59588⟩, step59589⟩, True.intro⟩, True.intro⟩, step59590⟩, True.intro⟩, step59591⟩, step59592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27691 : Forces 13 101 9 [1,3,0,0,0,6,8,2,0,0,7,5] [] Required := by
  refine priced 10001 [(532,p 0x32c98940b49c524c4512c518828c2),(106,p 0x1954a4a04a4e34b24418820c2),(532,p 0xca64a5034b24318818c2),(213,p 0xba64a5034b24318818c2),(532,p 0xba64a5034b1c318818c2)] ?_
  decide +kernel

theorem step27692 : Forces 13 101 9 [1,3,0,0,0,6,0,2,8,0,7,5] [] Required := by
  refine priced 68 [(3,p 0x32629231482a49cc44f2c518828c2),(1,p 0x32629231482a49cc44d2c518828c2),(3,p 0x32629231482649cc44d2c518828c2),(1,p 0x294a2641cc3491c318818c2)] ?_
  decide +kernel

theorem step59593 : Forces 13 101 10 [1,3,0,0,0,6,0,2,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59594 : Forces 13 101 10 [1,3,9,0,0,6,0,2,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step112030 : Forces 13 101 11 [1,3,0,9,0,6,0,2,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112031 : Forces 13 101 11 [1,3,10,9,0,6,0,2,0,8,7,5] [] Required := by
  refine priced 9999 [(235,p 0x64c4a0990730d18a40c51852882942),(353,p 0xc98941320e61a2948),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step112032 : Forces 13 101 11 [1,3,0,9,10,6,0,2,0,8,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112033 : Forces 13 101 11 [1,3,0,9,0,6,10,2,0,8,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112034 : Forces 13 101 11 [1,3,0,9,0,6,0,2,10,8,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59595 : Forces 13 101 10 [1,3,0,9,0,6,0,2,0,8,7,5] [] Required := by
  refine splitGap ?_ step112030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112031⟩, True.intro⟩, step112032⟩, True.intro⟩, step112033⟩, True.intro⟩, step112034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59596 : Forces 13 101 10 [1,3,0,0,9,6,0,2,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step59597 : Forces 13 101 10 [1,3,0,0,0,6,9,2,0,8,7,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step59598 : Forces 13 101 10 [1,3,0,0,0,6,0,2,9,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27693 : Forces 13 101 9 [1,3,0,0,0,6,0,2,0,8,7,5] [] Required := by
  refine splitGap ?_ step59593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59594⟩, step59595⟩, step59596⟩, True.intro⟩, step59597⟩, True.intro⟩, step59598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12661 : Forces 13 101 8 [1,3,0,0,0,6,0,2,0,0,7,5] [] Required := by
  refine splitGap ?_ step27687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27688⟩, step27689⟩, step27690⟩, True.intro⟩, step27691⟩, True.intro⟩, step27692⟩, step27693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5744 : Forces 13 101 7 [1,3,0,0,0,6,0,2,0,0,0,5] [] Required := by
  refine splitGap ?_ step12654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12655⟩, step12656⟩, step12657⟩, True.intro⟩, step12658⟩, True.intro⟩, step12659⟩, step12660⟩, step12661⟩, True.intro⟩
  decide +kernel

theorem step5745 : Forces 13 101 7 [1,3,0,0,0,0,6,2,0,0,0,5] [] Required := by
  refine priced 10001 [(513,p 0x1965931281693934512c518828c2),(769,p 0x19655292812939144b24418820c2),(256,p 0xc94a50d2c91c318818c2),(257,p 0x17294a162108)] ?_
  decide +kernel

theorem step5746 : Forces 13 101 7 [1,3,0,0,0,0,0,2,6,0,0,5] [] Required := by
  refine priced 10002 [(247,p 0x1964c52462905d54cf2c518828c2),(494,p 0x1964c52462904d344f2c518828c2),(247,p 0x1964c52462904d344d2c518828c2),(61,p 0x195ca52452904d334924418820c2),(124,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step12662 : Forces 13 101 8 [1,3,0,0,0,0,0,2,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step12663 : Forces 13 101 8 [1,3,7,0,0,0,0,2,0,6,0,5] [] Required := by
  refine priced 10001 [(702,p 0xc98b51931282a9a268c41852082902),(175,p 0xc98b5152928268a258a41842082102),(351,p 0xc98b51529282289a48841842082102),(526,p 0x192d6a226962108),(702,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step12664 : Forces 13 101 8 [1,3,0,7,0,0,0,2,0,6,0,5] [] Required := by
  refine priced 10005 [(240,p 0xc98b51931282eaa2414834618830c2),(59,p 0xc98b51931282eaa2414834518828c2),(240,p 0xc98b51931282a9a2414834518828c2),(180,p 0xc98b51931282a9a239482c518828c2),(329,p 0xc98b51529282289a294824418820c2),(90,p 0xc98b51325282289a294824418820c2)] ?_
  decide +kernel

theorem step27694 : Forces 13 101 9 [1,3,0,0,7,0,0,2,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step27695 : Forces 13 101 9 [1,3,8,0,7,0,0,2,0,6,0,5] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c9894154c831468c41852082902),(454,p 0x64c5a8a94941344831468a41852082902),(1364,p 0x64b5a899294113463142108)] ?_
  decide +kernel

theorem step27696 : Forces 13 101 9 [1,3,0,8,7,0,0,2,0,6,0,5] [] Required := by
  refine priced 9997 [(345,p 0x64c5a8c9894154c8314418834618828c2),(345,p 0x64c5a8c9894134c831439882c518828c2),(344,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step27697 : Forces 13 101 9 [1,3,0,0,7,8,0,2,0,6,0,5] [] Required := by
  refine priced 10001 [(130,p 0x64c5a8c98941728e612729134618830c2),(65,p 0x64c5a8c98941524e610729134618830c2),(130,p 0x64c5a8c98941524e610728f34618830c2),(454,p 0x64c5a8c98941524e610728d34518828c2),(520,p 0x3262d44c94a0890730b1c318818c2)] ?_
  decide +kernel

theorem step27698 : Forces 13 101 9 [1,3,0,0,7,0,8,2,0,6,0,5] [] Required := by
  refine priced 10000 [(110,p 0x64c5a8c98940b49c990629134518828c2),(220,p 0x64c5a8c98940b49c990628f2c518828c2),(110,p 0x64c5a8c98940a49c990628f2c518828c2),(109,p 0x64c5a8b96940a49c890628f2c518828c2),(330,p 0x64c5a8b96940a49c890628d2c518828c2),(659,p 0x3262d44c94a088c628b1c318818c2)] ?_
  decide +kernel

theorem step27699 : Forces 13 101 9 [1,3,0,0,7,0,0,2,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step59599 : Forces 13 101 10 [1,3,0,0,7,0,0,2,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step59600 : Forces 13 101 10 [1,3,9,0,7,0,0,2,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step59601 : Forces 13 101 10 [1,3,0,9,7,0,0,2,0,6,8,5] [] Required := by
  refine priced 10004 [(870,p 0xc9894154c8314418834518828c2),(217,p 0x4c94a089a318a24418820c2)] ?_
  decide +kernel

theorem step112035 : Forces 13 101 11 [1,3,0,0,7,9,0,2,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112036 : Forces 13 101 11 [1,3,10,0,7,9,0,2,0,6,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step112037 : Forces 13 101 11 [1,3,0,10,7,9,0,2,0,6,8,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112038 : Forces 13 101 11 [1,3,0,0,7,9,10,2,0,6,8,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step112039 : Forces 13 101 11 [1,3,0,0,7,9,0,2,10,6,8,5] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step59602 : Forces 13 101 10 [1,3,0,0,7,9,0,2,0,6,8,5] [] Required := by
  refine splitGap ?_ step112035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112036⟩, step112037⟩, True.intro⟩, True.intro⟩, step112038⟩, True.intro⟩, step112039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59603 : Forces 13 101 10 [1,3,0,0,7,0,9,2,0,6,8,5] [] Required := by
  refine priced 10000 [(351,p 0xc98940a49c99062912c518828c2),(526,p 0xc96940a49c890628d2c518828c2),(702,p 0x4c94a088c628b1c318818c2)] ?_
  decide +kernel

theorem step59604 : Forces 13 101 10 [1,3,0,0,7,0,0,2,9,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step27700 : Forces 13 101 9 [1,3,0,0,7,0,0,2,0,6,8,5] [] Required := by
  refine splitGap ?_ step59599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59600⟩, step59601⟩, True.intro⟩, step59602⟩, step59603⟩, True.intro⟩, step59604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12665 : Forces 13 101 8 [1,3,0,0,7,0,0,2,0,6,0,5] [] Required := by
  refine splitGap ?_ step27694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27695⟩, step27696⟩, True.intro⟩, step27697⟩, step27698⟩, True.intro⟩, step27699⟩, True.intro⟩, step27700⟩, True.intro⟩
  decide +kernel

theorem step27701 : Forces 13 101 9 [1,3,0,0,0,7,0,2,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27702 : Forces 13 101 9 [1,3,8,0,0,7,0,2,0,6,0,5] [] Required := by
  refine priced 10001 [(588,p 0x64c5a8c98941524e62268c41852082902),(785,p 0x64c5a8a94941120e61e58841842082102),(196,p 0x64c5a8992941120e61a2108)] ?_
  decide +kernel

theorem step27703 : Forces 13 101 9 [1,3,0,8,0,7,0,2,0,6,0,5] [] Required := by
  refine priced 10002 [(606,p 0x64c5a8c98941728e622414834618830c2),(152,p 0x64c5a8b94941320e61a314824418820c2),(303,p 0x64c5a8a94941120e61a294824418820c2),(151,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step27704 : Forces 13 101 9 [1,3,0,0,8,7,0,2,0,6,0,5] [] Required := by
  refine priced 10001 [(130,p 0x64c5a8c98941728e612729134618830c2),(65,p 0x64c5a8c98941524e610729134618830c2),(130,p 0x64c5a8c98941524e610728f34618830c2),(454,p 0x64c5a8c98941524e610728d34518828c2),(520,p 0x3262d44c94a0890730b1c318818c2)] ?_
  decide +kernel

theorem step27705 : Forces 13 101 9 [1,3,0,0,0,7,8,2,0,6,0,5] [] Required := by
  refine priced 10002 [(435,p 0x64c5a8c98940b49c524c45134618830c2),(217,p 0x64c5a8b94940a49c4a4c44d24418820c2),(290,p 0x3262d454a4a04a4e34b24418820c2),(580,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step27706 : Forces 13 101 9 [1,3,0,0,0,7,0,2,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59605 : Forces 13 101 10 [1,3,0,0,0,7,0,2,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59606 : Forces 13 101 10 [1,3,9,0,0,7,0,2,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step59607 : Forces 13 101 10 [1,3,0,9,0,7,0,2,0,6,8,5] [] Required := by
  refine priced 102 [(5,p 0xc98941728e622414834618830c2),(3,p 0xb96941320e622314824418820c2),(2,p 0xb94941120e61a314824418820c2),(2,p 0xa92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step112040 : Forces 13 101 11 [1,3,0,0,9,7,0,2,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112041 : Forces 13 101 11 [1,3,10,0,9,7,0,2,0,6,8,5] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step112042 : Forces 13 101 11 [1,3,0,10,9,7,0,2,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step112043 : Forces 13 101 11 [1,3,0,0,9,7,10,2,0,6,8,5] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step112044 : Forces 13 101 11 [1,3,0,0,9,7,0,2,10,6,8,5] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step59608 : Forces 13 101 10 [1,3,0,0,9,7,0,2,0,6,8,5] [] Required := by
  refine splitGap ?_ step112040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112041⟩, step112042⟩, True.intro⟩, True.intro⟩, step112043⟩, True.intro⟩, step112044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59609 : Forces 13 101 10 [1,3,0,0,0,7,9,2,0,6,8,5] [] Required := by
  refine priced 10002 [(345,p 0xc98940b49c524c4512c518828c2),(689,p 0x2a525034b24318818c2),(1380,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step59610 : Forces 13 101 10 [1,3,0,0,0,7,0,2,9,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27707 : Forces 13 101 9 [1,3,0,0,0,7,0,2,0,6,8,5] [] Required := by
  refine splitGap ?_ step59605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59606⟩, step59607⟩, step59608⟩, True.intro⟩, step59609⟩, True.intro⟩, step59610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12666 : Forces 13 101 8 [1,3,0,0,0,7,0,2,0,6,0,5] [] Required := by
  refine splitGap ?_ step27701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27702⟩, step27703⟩, step27704⟩, True.intro⟩, step27705⟩, True.intro⟩, step27706⟩, True.intro⟩, step27707⟩, True.intro⟩
  decide +kernel

theorem step12667 : Forces 13 101 8 [1,3,0,0,0,0,7,2,0,6,0,5] [] Required := by
  refine priced 9999 [(588,p 0xc98b51931281693934512c518828c2),(588,p 0xc98b515292812939144b24418820c2),(295,p 0xc96b50d2c91c318818c2),(294,p 0x192d6a1a59218c6)] ?_
  decide +kernel

theorem step12668 : Forces 13 101 8 [1,3,0,0,0,0,0,2,7,6,0,5] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step27708 : Forces 13 101 9 [1,3,0,0,0,0,0,2,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step27709 : Forces 13 101 9 [1,3,8,0,0,0,0,2,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step59611 : Forces 13 101 10 [1,3,0,8,0,0,0,2,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step59612 : Forces 13 101 10 [1,3,9,8,0,0,0,2,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step59613 : Forces 13 101 10 [1,3,0,8,9,0,0,2,0,6,7,5] [] Required := by
  refine priced 10004 [(870,p 0xc9894154c8314418834518828c2),(217,p 0x4c94a089a318a24418820c2)] ?_
  decide +kernel

theorem step112045 : Forces 13 101 11 [1,3,0,8,0,9,0,2,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112046 : Forces 13 101 11 [1,3,10,8,0,9,0,2,0,6,7,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step112047 : Forces 13 101 11 [1,3,0,8,10,9,0,2,0,6,7,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step112048 : Forces 13 101 11 [1,3,0,8,0,9,10,2,0,6,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112049 : Forces 13 101 11 [1,3,0,8,0,9,0,2,10,6,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59614 : Forces 13 101 10 [1,3,0,8,0,9,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step112045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112046⟩, True.intro⟩, step112047⟩, True.intro⟩, step112048⟩, True.intro⟩, step112049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59615 : Forces 13 101 10 [1,3,0,8,0,0,9,2,0,6,7,5] [] Required := by
  refine priced 10001 [(682,p 0xc98940b49c9a241482c518828c2),(454,p 0x54a4a089a294824418820c2),(1137,p 0x34529418c6)] ?_
  decide +kernel

theorem step59616 : Forces 13 101 10 [1,3,0,8,0,0,0,2,9,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step27710 : Forces 13 101 9 [1,3,0,8,0,0,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step59611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59612⟩, True.intro⟩, step59613⟩, step59614⟩, step59615⟩, True.intro⟩, step59616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59617 : Forces 13 101 10 [1,3,0,0,8,0,0,2,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step59618 : Forces 13 101 10 [1,3,9,0,8,0,0,2,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step59619 : Forces 13 101 10 [1,3,0,9,8,0,0,2,0,6,7,5] [] Required := by
  refine priced 10004 [(870,p 0xc9894154c8314418834518828c2),(217,p 0x4c94a089a318a24418820c2)] ?_
  decide +kernel

theorem step112050 : Forces 13 101 11 [1,3,0,0,8,9,0,2,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112051 : Forces 13 101 11 [1,3,10,0,8,9,0,2,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step112052 : Forces 13 101 11 [1,3,0,10,8,9,0,2,0,6,7,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step112053 : Forces 13 101 11 [1,3,0,0,8,9,10,2,0,6,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112054 : Forces 13 101 11 [1,3,0,0,8,9,0,2,10,6,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59620 : Forces 13 101 10 [1,3,0,0,8,9,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step112050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112051⟩, step112052⟩, True.intro⟩, True.intro⟩, step112053⟩, True.intro⟩, step112054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59621 : Forces 13 101 10 [1,3,0,0,8,0,9,2,0,6,7,5] [] Required := by
  refine priced 10001 [(323,p 0xc98940b49c99062912c518828c2),(483,p 0xc98940a49c890628d2c518828c2),(646,p 0x4c94a088c628b1c318818c2),(806,p 0x18c61218c6)] ?_
  decide +kernel

theorem step59622 : Forces 13 101 10 [1,3,0,0,8,0,0,2,9,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step27711 : Forces 13 101 9 [1,3,0,0,8,0,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step59617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59618⟩, step59619⟩, True.intro⟩, step59620⟩, step59621⟩, True.intro⟩, step59622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59623 : Forces 13 101 10 [1,3,0,0,0,8,0,2,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step59624 : Forces 13 101 10 [1,3,9,0,0,8,0,2,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step112055 : Forces 13 101 11 [1,3,0,9,0,8,0,2,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112056 : Forces 13 101 11 [1,3,10,9,0,8,0,2,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step112057 : Forces 13 101 11 [1,3,0,9,10,8,0,2,0,6,7,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step112058 : Forces 13 101 11 [1,3,0,9,0,8,10,2,0,6,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112059 : Forces 13 101 11 [1,3,0,9,0,8,0,2,10,6,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59625 : Forces 13 101 10 [1,3,0,9,0,8,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step112055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112056⟩, True.intro⟩, step112057⟩, True.intro⟩, step112058⟩, True.intro⟩, step112059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112060 : Forces 13 101 11 [1,3,0,0,9,8,0,2,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step112061 : Forces 13 101 11 [1,3,10,0,9,8,0,2,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step112062 : Forces 13 101 11 [1,3,0,10,9,8,0,2,0,6,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112063 : Forces 13 101 11 [1,3,0,0,9,8,10,2,0,6,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step112064 : Forces 13 101 11 [1,3,0,0,9,8,0,2,10,6,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step59626 : Forces 13 101 10 [1,3,0,0,9,8,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step112060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112061⟩, step112062⟩, True.intro⟩, True.intro⟩, step112063⟩, True.intro⟩, step112064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59627 : Forces 13 101 10 [1,3,0,0,0,8,9,2,0,6,7,5] [] Required := by
  refine priced 10002 [(345,p 0xc98940b49c524c4512c518828c2),(689,p 0x2a525034b24318818c2),(1380,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step59628 : Forces 13 101 10 [1,3,0,0,0,8,0,2,9,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step27712 : Forces 13 101 9 [1,3,0,0,0,8,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step59623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59624⟩, step59625⟩, step59626⟩, True.intro⟩, step59627⟩, True.intro⟩, step59628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27713 : Forces 13 101 9 [1,3,0,0,0,0,8,2,0,6,7,5] [] Required := by
  refine priced 9999 [(256,p 0x1931281693954512c518828c2),(513,p 0x19312816939344d2c518828c2),(257,p 0x99294112c91c318818c2),(2307,p 0x1a59218c6)] ?_
  decide +kernel

theorem step27714 : Forces 13 101 9 [1,3,0,0,0,0,0,2,8,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step12669 : Forces 13 101 8 [1,3,0,0,0,0,0,2,0,6,7,5] [] Required := by
  refine splitGap ?_ step27708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27709⟩, step27710⟩, step27711⟩, step27712⟩, step27713⟩, True.intro⟩, step27714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5747 : Forces 13 101 7 [1,3,0,0,0,0,0,2,0,6,0,5] [] Required := by
  refine splitGap ?_ step12662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12663⟩, step12664⟩, step12665⟩, step12666⟩, step12667⟩, True.intro⟩, step12668⟩, True.intro⟩, step12669⟩, True.intro⟩
  decide +kernel

end Pure13L101
