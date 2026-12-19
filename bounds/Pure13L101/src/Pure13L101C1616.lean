import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42563 : Forces 13 101 9 [1,0,6,0,0,4,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step150495 : Forces 13 101 11 [1,8,6,0,0,4,0,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step229721 : Forces 13 101 12 [1,8,6,10,0,4,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229722 : Forces 13 101 12 [1,8,6,10,11,4,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229723 : Forces 13 101 12 [1,8,6,10,0,4,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step323610 : Forces 13 101 13 [1,8,6,10,0,4,0,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323611 : Forces 13 101 13 [1,8,6,10,12,4,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323612 : Forces 13 101 13 [1,8,6,10,0,4,12,7,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step323613 : Forces 13 101 13 [1,8,6,10,0,4,0,7,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step229724 : Forces 13 101 12 [1,8,6,10,0,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step323610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323611⟩, True.intro⟩, step323612⟩, True.intro⟩, True.intro⟩, step323613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229725 : Forces 13 101 12 [1,8,6,10,0,4,0,7,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step150496 : Forces 13 101 11 [1,8,6,10,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229722⟩, True.intro⟩, step229723⟩, True.intro⟩, step229724⟩, step229725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150497 : Forces 13 101 11 [1,8,6,0,10,4,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step150498 : Forces 13 101 11 [1,8,6,0,0,4,10,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step229726 : Forces 13 101 12 [1,8,6,0,0,4,0,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step229727 : Forces 13 101 12 [1,8,6,11,0,4,0,7,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step229728 : Forces 13 101 12 [1,8,6,0,11,4,0,7,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step229729 : Forces 13 101 12 [1,8,6,0,0,4,11,7,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step229730 : Forces 13 101 12 [1,8,6,0,0,4,0,7,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step150499 : Forces 13 101 11 [1,8,6,0,0,4,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step229726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229727⟩, step229728⟩, True.intro⟩, step229729⟩, True.intro⟩, True.intro⟩, step229730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150500 : Forces 13 101 11 [1,8,6,0,0,4,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step88137 : Forces 13 101 10 [1,8,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step150495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150496⟩, step150497⟩, True.intro⟩, step150498⟩, True.intro⟩, step150499⟩, step150500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42564 : Forces 13 101 9 [1,8,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88137
  decide +kernel

theorem step88138 : Forces 13 101 10 [1,0,6,8,0,4,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step229731 : Forces 13 101 12 [1,9,6,8,0,4,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229732 : Forces 13 101 12 [1,9,6,8,11,4,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229733 : Forces 13 101 12 [1,9,6,8,0,4,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step323614 : Forces 13 101 13 [1,9,6,8,0,4,0,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323615 : Forces 13 101 13 [1,9,6,8,12,4,0,7,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step323616 : Forces 13 101 13 [1,9,6,8,0,4,12,7,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step323617 : Forces 13 101 13 [1,9,6,8,0,4,0,7,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step229734 : Forces 13 101 12 [1,9,6,8,0,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step323614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323615⟩, True.intro⟩, step323616⟩, True.intro⟩, True.intro⟩, step323617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229735 : Forces 13 101 12 [1,9,6,8,0,4,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150501 : Forces 13 101 11 [1,9,6,8,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229732⟩, True.intro⟩, step229733⟩, True.intro⟩, step229734⟩, step229735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88139 : Forces 13 101 10 [1,9,6,8,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150501
  decide +kernel

theorem step88140 : Forces 13 101 10 [1,0,6,8,9,4,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step150502 : Forces 13 101 11 [1,0,6,8,0,4,9,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step150503 : Forces 13 101 11 [1,10,6,8,0,4,9,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step150504 : Forces 13 101 11 [1,0,6,8,10,4,9,7,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step229736 : Forces 13 101 12 [1,0,6,8,0,4,9,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step229737 : Forces 13 101 12 [1,11,6,8,0,4,9,7,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step229738 : Forces 13 101 12 [1,0,6,8,11,4,9,7,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step229739 : Forces 13 101 12 [1,0,6,8,0,4,9,7,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step150505 : Forces 13 101 11 [1,0,6,8,0,4,9,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step229736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229737⟩, True.intro⟩, True.intro⟩, step229738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150506 : Forces 13 101 11 [1,0,6,8,0,4,9,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step88141 : Forces 13 101 10 [1,0,6,8,0,4,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step150502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150503⟩, True.intro⟩, True.intro⟩, step150504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150505⟩, step150506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150507 : Forces 13 101 11 [1,0,6,8,0,4,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step150508 : Forces 13 101 11 [1,10,6,8,0,4,0,7,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150509 : Forces 13 101 11 [1,0,6,8,10,4,0,7,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step150510 : Forces 13 101 11 [1,0,6,8,0,4,10,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step150511 : Forces 13 101 11 [1,0,6,8,0,4,0,7,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88142 : Forces 13 101 10 [1,0,6,8,0,4,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step150507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150508⟩, True.intro⟩, True.intro⟩, step150509⟩, True.intro⟩, step150510⟩, True.intro⟩, True.intro⟩, step150511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88143 : Forces 13 101 10 [1,0,6,8,0,4,0,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42565 : Forces 13 101 9 [1,0,6,8,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88139⟩, True.intro⟩, True.intro⟩, step88140⟩, True.intro⟩, step88141⟩, True.intro⟩, step88142⟩, step88143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88144 : Forces 13 101 10 [1,0,6,0,8,4,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step229740 : Forces 13 101 12 [1,9,6,0,8,4,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step229741 : Forces 13 101 12 [1,9,6,11,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step229742 : Forces 13 101 12 [1,9,6,0,8,4,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step390672 : Forces 13 101 14 [1,9,6,0,8,4,0,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390673 : Forces 13 101 14 [1,9,6,13,8,4,0,7,11,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step426274 : Forces 13 101 15 [1,9,6,0,8,4,13,7,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426275 : Forces 13 101 15 [1,9,6,14,8,4,13,7,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step426276 : Forces 13 101 15 [1,9,6,0,8,4,13,7,11,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step390674 : Forces 13 101 14 [1,9,6,0,8,4,13,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step426274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390675 : Forces 13 101 14 [1,9,6,0,8,4,0,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step323618 : Forces 13 101 13 [1,9,6,0,8,4,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step390672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390673⟩, True.intro⟩, True.intro⟩, step390674⟩, True.intro⟩, True.intro⟩, step390675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229743 : Forces 13 101 12 [1,9,6,0,8,4,0,7,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step323618
  decide +kernel

theorem step229744 : Forces 13 101 12 [1,9,6,0,8,4,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150512 : Forces 13 101 11 [1,9,6,0,8,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step229740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229741⟩, True.intro⟩, True.intro⟩, step229742⟩, True.intro⟩, step229743⟩, step229744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88145 : Forces 13 101 10 [1,9,6,0,8,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150512
  decide +kernel

theorem step88146 : Forces 13 101 10 [1,0,6,9,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88147 : Forces 13 101 10 [1,0,6,0,8,4,9,7,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step150513 : Forces 13 101 11 [1,0,6,0,8,4,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step150514 : Forces 13 101 11 [1,10,6,0,8,4,0,7,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150515 : Forces 13 101 11 [1,0,6,10,8,4,0,7,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step150516 : Forces 13 101 11 [1,0,6,0,8,4,10,7,9,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step150517 : Forces 13 101 11 [1,0,6,0,8,4,0,7,9,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step88148 : Forces 13 101 10 [1,0,6,0,8,4,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step150513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150514⟩, True.intro⟩, step150515⟩, True.intro⟩, True.intro⟩, step150516⟩, True.intro⟩, True.intro⟩, step150517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88149 : Forces 13 101 10 [1,0,6,0,8,4,0,7,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42566 : Forces 13 101 9 [1,0,6,0,8,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88145⟩, True.intro⟩, step88146⟩, True.intro⟩, True.intro⟩, step88147⟩, True.intro⟩, step88148⟩, step88149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88150 : Forces 13 101 10 [1,0,6,0,0,4,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step88151 : Forces 13 101 10 [1,9,6,0,0,4,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step88152 : Forces 13 101 10 [1,0,6,9,0,4,8,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88153 : Forces 13 101 10 [1,0,6,0,9,4,8,7,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step150518 : Forces 13 101 11 [1,0,6,0,0,4,8,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150519 : Forces 13 101 11 [1,10,6,0,0,4,8,7,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step150520 : Forces 13 101 11 [1,0,6,10,0,4,8,7,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step150521 : Forces 13 101 11 [1,0,6,0,10,4,8,7,9,0,3,2] [] Required := by
  refine priced 10006 [(227,p 0x64c5246290314716a31120831a3082),(228,p 0x326292314818a39120831a3082),(1363,p 0x18a50910830e1882)] ?_
  decide +kernel

theorem step150522 : Forces 13 101 11 [1,0,6,0,0,4,8,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step88154 : Forces 13 101 10 [1,0,6,0,0,4,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step150518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150519⟩, True.intro⟩, step150520⟩, step150521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88155 : Forces 13 101 10 [1,0,6,0,0,4,8,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42567 : Forces 13 101 9 [1,0,6,0,0,4,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step88150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88151⟩, True.intro⟩, step88152⟩, step88153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88154⟩, step88155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88156 : Forces 13 101 10 [1,0,6,0,0,4,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step88157 : Forces 13 101 10 [1,9,6,0,0,4,0,7,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step88158 : Forces 13 101 10 [1,0,6,9,0,4,0,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step150523 : Forces 13 101 11 [1,0,6,0,9,4,0,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step323619 : Forces 13 101 13 [1,10,6,0,9,4,0,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step323620 : Forces 13 101 13 [1,10,6,12,9,4,0,7,8,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0xc98a48c520a92730939439c8),(179,p 0xc98a48c520992730939439c8),(178,p 0x32629229481e39cc)] ?_
  decide +kernel

theorem step323621 : Forces 13 101 13 [1,10,6,0,9,4,12,7,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323622 : Forces 13 101 13 [1,10,6,0,9,4,0,7,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229745 : Forces 13 101 12 [1,10,6,0,9,4,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step323619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step323620⟩, True.intro⟩, True.intro⟩, step323621⟩, True.intro⟩, True.intro⟩, step323622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150524 : Forces 13 101 11 [1,10,6,0,9,4,0,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229745
  decide +kernel

theorem step150525 : Forces 13 101 11 [1,0,6,10,9,4,0,7,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step150526 : Forces 13 101 11 [1,0,6,0,9,4,10,7,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step150527 : Forces 13 101 11 [1,0,6,0,9,4,0,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88159 : Forces 13 101 10 [1,0,6,0,9,4,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step150523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150524⟩, True.intro⟩, step150525⟩, True.intro⟩, True.intro⟩, step150526⟩, True.intro⟩, True.intro⟩, step150527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150528 : Forces 13 101 11 [1,0,6,0,0,4,9,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150529 : Forces 13 101 11 [1,10,6,0,0,4,9,7,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step150530 : Forces 13 101 11 [1,0,6,10,0,4,9,7,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step150531 : Forces 13 101 11 [1,0,6,0,10,4,9,7,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step150532 : Forces 13 101 11 [1,0,6,0,0,4,9,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88160 : Forces 13 101 10 [1,0,6,0,0,4,9,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step150528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150529⟩, True.intro⟩, step150530⟩, step150531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88161 : Forces 13 101 10 [1,0,6,0,0,4,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42568 : Forces 13 101 9 [1,0,6,0,0,4,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step88156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88157⟩, True.intro⟩, step88158⟩, step88159⟩, True.intro⟩, step88160⟩, True.intro⟩, True.intro⟩, step88161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88162 : Forces 13 101 10 [1,0,6,0,0,4,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step88163 : Forces 13 101 10 [1,9,6,0,0,4,0,7,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x2e4a503c73986922106),(3333,p 0x4a523c73986922106)] ?_
  decide +kernel

theorem step150533 : Forces 13 101 11 [1,0,6,9,0,4,0,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150534 : Forces 13 101 11 [1,10,6,9,0,4,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step150535 : Forces 13 101 11 [1,0,6,9,10,4,0,7,0,8,3,2] [] Required := by
  refine priced 40 [(3,p 0x192d282241cc1ce5122082),(3,p 0x1929282241cc1ce5122082),(1,p 0x1294911ce60e1882),(7,p 0x39ce)] ?_
  decide +kernel

theorem step323623 : Forces 13 101 13 [1,0,6,9,0,4,10,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step323624 : Forces 13 101 13 [1,12,6,9,0,4,10,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step323625 : Forces 13 101 13 [1,0,6,9,12,4,10,7,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step323626 : Forces 13 101 13 [1,0,6,9,0,4,10,7,12,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step229746 : Forces 13 101 12 [1,0,6,9,0,4,10,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step323623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step323624⟩, True.intro⟩, True.intro⟩, step323625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150536 : Forces 13 101 11 [1,0,6,9,0,4,10,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step229746
  decide +kernel

theorem step150537 : Forces 13 101 11 [1,0,6,9,0,4,0,7,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88164 : Forces 13 101 10 [1,0,6,9,0,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step150533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150534⟩, True.intro⟩, True.intro⟩, step150535⟩, True.intro⟩, step150536⟩, True.intro⟩, step150537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88165 : Forces 13 101 10 [1,0,6,0,9,4,0,7,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step88166 : Forces 13 101 10 [1,0,6,0,0,4,9,7,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step88167 : Forces 13 101 10 [1,0,6,0,0,4,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42569 : Forces 13 101 9 [1,0,6,0,0,4,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step88162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88163⟩, True.intro⟩, step88164⟩, step88165⟩, True.intro⟩, step88166⟩, True.intro⟩, step88167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19193 : Forces 13 101 8 [1,0,6,0,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42564⟩, True.intro⟩, step42565⟩, step42566⟩, True.intro⟩, step42567⟩, True.intro⟩, step42568⟩, step42569⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
