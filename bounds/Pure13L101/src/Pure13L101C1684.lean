import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43074 : Forces 13 101 9 [1,0,6,0,0,0,0,4,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step152373 : Forces 13 101 11 [1,8,6,0,0,0,0,4,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step152374 : Forces 13 101 11 [1,8,6,10,0,0,0,4,7,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c52462904d13462902946),(4445,p 0x79a294a)] ?_
  decide +kernel

theorem step327689 : Forces 13 101 13 [1,8,6,0,10,0,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step327690 : Forces 13 101 13 [1,8,6,12,10,0,0,4,7,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a4134463143188),(4445,p 0x1e318c)] ?_
  decide +kernel

theorem step393705 : Forces 13 101 14 [1,8,6,0,10,12,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step393706 : Forces 13 101 14 [1,8,6,13,10,12,0,4,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step448791 : Forces 13 101 17 [1,8,6,0,10,12,13,4,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448792 : Forces 13 101 17 [1,8,6,16,10,12,13,4,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step448793 : Forces 13 101 17 [1,8,6,0,10,12,13,4,7,16,3,2] [] Required := by
  refine priced 10001 [(833,p 0x68a41842082102),(834,p 0x58841842082102)] ?_
  decide +kernel

theorem step442859 : Forces 13 101 16 [1,8,6,0,10,12,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step448791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427930 : Forces 13 101 15 [1,8,6,0,10,12,13,4,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442859
  decide +kernel

theorem step393707 : Forces 13 101 14 [1,8,6,0,10,12,13,4,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427930
  decide +kernel

theorem step393708 : Forces 13 101 14 [1,8,6,0,10,12,0,4,7,13,3,2] [] Required := by
  refine priced 3 [(1,p 0x20e7162106)] ?_
  decide +kernel

theorem step327691 : Forces 13 101 13 [1,8,6,0,10,12,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393706⟩, True.intro⟩, True.intro⟩, step393707⟩, True.intro⟩, True.intro⟩, step393708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327692 : Forces 13 101 13 [1,8,6,0,10,0,12,4,7,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step327693 : Forces 13 101 13 [1,8,6,0,10,0,0,4,7,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232887 : Forces 13 101 12 [1,8,6,0,10,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step327689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327690⟩, True.intro⟩, step327691⟩, step327692⟩, True.intro⟩, True.intro⟩, step327693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152375 : Forces 13 101 11 [1,8,6,0,10,0,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step232887
  decide +kernel

theorem step327694 : Forces 13 101 13 [1,8,6,0,0,10,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step327695 : Forces 13 101 13 [1,8,6,12,0,10,0,4,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992731118a40c51852882942),(741,p 0x32629231482649cc3462902946),(2593,p 0x739c294a)] ?_
  decide +kernel

theorem step393709 : Forces 13 101 14 [1,8,6,0,12,10,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step448794 : Forces 13 101 17 [1,8,6,13,12,10,0,4,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448795 : Forces 13 101 17 [1,8,6,13,12,10,16,4,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step448796 : Forces 13 101 17 [1,8,6,13,12,10,0,4,7,16,3,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step442860 : Forces 13 101 16 [1,8,6,13,12,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step448794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448795⟩, True.intro⟩, True.intro⟩, step448796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427931 : Forces 13 101 15 [1,8,6,13,12,10,0,4,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442860
  decide +kernel

theorem step393710 : Forces 13 101 14 [1,8,6,13,12,10,0,4,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427931
  decide +kernel

theorem step448797 : Forces 13 101 17 [1,8,6,0,12,10,13,4,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448798 : Forces 13 101 17 [1,8,6,16,12,10,13,4,7,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step448799 : Forces 13 101 17 [1,8,6,0,12,10,13,4,7,16,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step442861 : Forces 13 101 16 [1,8,6,0,12,10,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step448797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427932 : Forces 13 101 15 [1,8,6,0,12,10,13,4,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step442861
  decide +kernel

theorem step393711 : Forces 13 101 14 [1,8,6,0,12,10,13,4,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step427932
  decide +kernel

theorem step393712 : Forces 13 101 14 [1,8,6,0,12,10,0,4,7,13,3,2] [] Required := by
  refine priced 3 [(1,p 0x20e7162106)] ?_
  decide +kernel

theorem step327696 : Forces 13 101 13 [1,8,6,0,12,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393710⟩, True.intro⟩, True.intro⟩, step393711⟩, True.intro⟩, True.intro⟩, step393712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327697 : Forces 13 101 13 [1,8,6,0,0,10,12,4,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step327698 : Forces 13 101 13 [1,8,6,0,0,10,0,4,7,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step232888 : Forces 13 101 12 [1,8,6,0,0,10,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step327694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327695⟩, step327696⟩, True.intro⟩, step327697⟩, True.intro⟩, True.intro⟩, step327698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152376 : Forces 13 101 11 [1,8,6,0,0,10,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step232888
  decide +kernel

theorem step152377 : Forces 13 101 11 [1,8,6,0,0,0,10,4,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step152378 : Forces 13 101 11 [1,8,6,0,0,0,0,4,7,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step89534 : Forces 13 101 10 [1,8,6,0,0,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step152373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152374⟩, step152375⟩, step152376⟩, step152377⟩, True.intro⟩, True.intro⟩, step152378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43075 : Forces 13 101 9 [1,8,6,0,0,0,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89534
  decide +kernel

theorem step89535 : Forces 13 101 10 [1,0,6,8,0,0,0,4,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step89536 : Forces 13 101 10 [1,9,6,8,0,0,0,4,7,0,3,2] [] Required := by
  refine priced 10001 [(870,p 0x19314918a4134cf18a40c51852882942),(434,p 0x325a924d13452902946),(435,p 0x89a294a),(870,p 0x1e318c)] ?_
  decide +kernel

theorem step89537 : Forces 13 101 10 [1,0,6,8,9,0,0,4,7,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step152379 : Forces 13 101 11 [1,0,6,8,0,9,0,4,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step152380 : Forces 13 101 11 [1,10,6,8,0,9,0,4,7,0,3,2] [] Required := by
  refine collision 0 2 7 9 11 ?_
  decide +kernel

theorem step152381 : Forces 13 101 11 [1,0,6,8,10,9,0,4,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step152382 : Forces 13 101 11 [1,0,6,8,0,9,10,4,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step152383 : Forces 13 101 11 [1,0,6,8,0,9,0,4,7,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step89538 : Forces 13 101 10 [1,0,6,8,0,9,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step152379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152380⟩, True.intro⟩, True.intro⟩, step152381⟩, True.intro⟩, step152382⟩, True.intro⟩, True.intro⟩, step152383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89539 : Forces 13 101 10 [1,0,6,8,0,0,9,4,7,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c9a2394818a3162882),(834,p 0xd14a50a1082),(833,p 0x18c60a1082)] ?_
  decide +kernel

theorem step89540 : Forces 13 101 10 [1,0,6,8,0,0,0,4,7,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step43076 : Forces 13 101 9 [1,0,6,8,0,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step89535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89536⟩, True.intro⟩, True.intro⟩, step89537⟩, step89538⟩, step89539⟩, True.intro⟩, True.intro⟩, step89540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89541 : Forces 13 101 10 [1,0,6,0,8,0,0,4,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step327699 : Forces 13 101 13 [1,9,6,0,8,0,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step327700 : Forces 13 101 13 [1,9,6,12,8,0,0,4,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062863103186)] ?_
  decide +kernel

theorem step393713 : Forces 13 101 14 [1,9,6,0,8,12,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step393714 : Forces 13 101 14 [1,9,6,13,8,12,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step427933 : Forces 13 101 15 [1,9,6,0,8,12,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427934 : Forces 13 101 15 [1,9,6,14,8,12,13,4,7,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step427935 : Forces 13 101 15 [1,9,6,0,8,12,13,4,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393715 : Forces 13 101 14 [1,9,6,0,8,12,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step427933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393716 : Forces 13 101 14 [1,9,6,0,8,12,0,4,7,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327701 : Forces 13 101 13 [1,9,6,0,8,12,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393714⟩, True.intro⟩, True.intro⟩, step393715⟩, True.intro⟩, True.intro⟩, step393716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327702 : Forces 13 101 13 [1,9,6,0,8,0,12,4,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327703 : Forces 13 101 13 [1,9,6,0,8,0,0,4,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232889 : Forces 13 101 12 [1,9,6,0,8,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step327699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327700⟩, True.intro⟩, step327701⟩, step327702⟩, True.intro⟩, True.intro⟩, step327703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152384 : Forces 13 101 11 [1,9,6,0,8,0,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step232889
  decide +kernel

theorem step89542 : Forces 13 101 10 [1,9,6,0,8,0,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152384
  decide +kernel

theorem step89543 : Forces 13 101 10 [1,0,6,9,8,0,0,4,7,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x19314918a4134c9314398818c3162882),(278,p 0x19314918a4134c8314398818c3162882),(277,p 0xc98a48c5209a6418a1cc4162882),(278,p 0xc98a48c5209a2398a18c4162882),(556,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step89544 : Forces 13 101 10 [1,0,6,0,8,9,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step89545 : Forces 13 101 10 [1,0,6,0,8,0,9,4,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step89546 : Forces 13 101 10 [1,0,6,0,8,0,0,4,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step43077 : Forces 13 101 9 [1,0,6,0,8,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step89541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89542⟩, True.intro⟩, step89543⟩, True.intro⟩, step89544⟩, step89545⟩, True.intro⟩, True.intro⟩, step89546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89547 : Forces 13 101 10 [1,0,6,0,0,8,0,4,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step327704 : Forces 13 101 13 [1,9,6,0,0,8,0,4,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step393717 : Forces 13 101 14 [1,9,6,12,0,8,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step427936 : Forces 13 101 15 [1,9,6,12,13,8,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427937 : Forces 13 101 15 [1,9,6,12,13,8,14,4,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step427938 : Forces 13 101 15 [1,9,6,12,13,8,0,4,7,14,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step393718 : Forces 13 101 14 [1,9,6,12,13,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step427936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427937⟩, True.intro⟩, True.intro⟩, step427938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427939 : Forces 13 101 15 [1,9,6,12,0,8,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427940 : Forces 13 101 15 [1,9,6,12,14,8,13,4,7,0,3,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step427941 : Forces 13 101 15 [1,9,6,12,0,8,13,4,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393719 : Forces 13 101 14 [1,9,6,12,0,8,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step427939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393720 : Forces 13 101 14 [1,9,6,12,0,8,0,4,7,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step327705 : Forces 13 101 13 [1,9,6,12,0,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393718⟩, True.intro⟩, step393719⟩, True.intro⟩, True.intro⟩, step393720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393721 : Forces 13 101 14 [1,9,6,0,12,8,0,4,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step427942 : Forces 13 101 15 [1,9,6,13,12,8,0,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step427943 : Forces 13 101 15 [1,9,6,13,12,8,14,4,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step427944 : Forces 13 101 15 [1,9,6,13,12,8,0,4,7,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393722 : Forces 13 101 14 [1,9,6,13,12,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step427942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427943⟩, True.intro⟩, True.intro⟩, step427944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427945 : Forces 13 101 15 [1,9,6,0,12,8,13,4,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427946 : Forces 13 101 15 [1,9,6,14,12,8,13,4,7,0,3,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step427947 : Forces 13 101 15 [1,9,6,0,12,8,13,4,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step393723 : Forces 13 101 14 [1,9,6,0,12,8,13,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step427945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393724 : Forces 13 101 14 [1,9,6,0,12,8,0,4,7,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327706 : Forces 13 101 13 [1,9,6,0,12,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step393721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393722⟩, True.intro⟩, True.intro⟩, step393723⟩, True.intro⟩, True.intro⟩, step393724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327707 : Forces 13 101 13 [1,9,6,0,0,8,12,4,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step327708 : Forces 13 101 13 [1,9,6,0,0,8,0,4,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step232890 : Forces 13 101 12 [1,9,6,0,0,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step327704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step327705⟩, step327706⟩, True.intro⟩, step327707⟩, True.intro⟩, True.intro⟩, step327708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152385 : Forces 13 101 11 [1,9,6,0,0,8,0,4,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step232890
  decide +kernel

theorem step89548 : Forces 13 101 10 [1,9,6,0,0,8,0,4,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152385
  decide +kernel

theorem step152386 : Forces 13 101 11 [1,0,6,9,0,8,0,4,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step152387 : Forces 13 101 11 [1,10,6,9,0,8,0,4,7,0,3,2] [] Required := by
  refine collision 0 2 7 9 11 ?_
  decide +kernel

theorem step152388 : Forces 13 101 11 [1,0,6,9,10,8,0,4,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step152389 : Forces 13 101 11 [1,0,6,9,0,8,10,4,7,0,3,2] [] Required := by
  refine priced 3334 [(20,p 0xc98a48c520628e314626494820a31a3082),(337,p 0x326292314822314818a3122082),(278,p 0x14a50e1882)] ?_
  decide +kernel

theorem step152390 : Forces 13 101 11 [1,0,6,9,0,8,0,4,7,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89549 : Forces 13 101 10 [1,0,6,9,0,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step152386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152387⟩, True.intro⟩, True.intro⟩, step152388⟩, True.intro⟩, step152389⟩, True.intro⟩, True.intro⟩, step152390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89550 : Forces 13 101 10 [1,0,6,0,9,8,0,4,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step89551 : Forces 13 101 10 [1,0,6,0,0,8,9,4,7,0,3,2] [] Required := by
  refine priced 10006 [(179,p 0x19314918a40c51c628c4d320831a3082),(714,p 0x64c524629044d1483122082),(893,p 0x529434910830e1882),(178,p 0x10840a1082)] ?_
  decide +kernel

theorem step89552 : Forces 13 101 10 [1,0,6,0,0,8,0,4,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step43078 : Forces 13 101 9 [1,0,6,0,0,8,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step89547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89548⟩, True.intro⟩, step89549⟩, step89550⟩, True.intro⟩, step89551⟩, True.intro⟩, True.intro⟩, step89552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43079 : Forces 13 101 9 [1,0,6,0,0,0,8,4,7,0,3,2] [] Required := by
  refine priced 10004 [(695,p 0x326292314818a3934cf1883162882),(33,p 0x326292314818a39344f1483162882),(34,p 0x326292314816a39344d1483122082),(894,p 0x14a50f2c910830e1882),(198,p 0x14a50a1082)] ?_
  decide +kernel

theorem step43080 : Forces 13 101 9 [1,0,6,0,0,0,0,4,7,8,3,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step19308 : Forces 13 101 8 [1,0,6,0,0,0,0,4,7,0,3,2] [] Required := by
  refine splitGap ?_ step43074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43075⟩, True.intro⟩, step43076⟩, step43077⟩, step43078⟩, step43079⟩, True.intro⟩, True.intro⟩, step43080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43081 : Forces 13 101 9 [1,0,6,0,0,0,0,4,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step43082 : Forces 13 101 9 [1,8,6,0,0,0,0,4,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291e6962108)] ?_
  decide +kernel

theorem step89553 : Forces 13 101 10 [1,0,6,8,0,0,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a2394814a3162882),(1,p 0xc92941344f18a4122082),(1,p 0x99294113cd14a40e1882)] ?_
  decide +kernel

theorem step89554 : Forces 13 101 10 [1,9,6,8,0,0,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89555 : Forces 13 101 10 [1,0,6,8,9,0,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc989413448314318818c3162882),(556,p 0x1118c60a1082),(555,p 0x22318c)] ?_
  decide +kernel

theorem step232891 : Forces 13 101 12 [1,0,6,8,0,9,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step232892 : Forces 13 101 12 [1,11,6,8,0,9,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step232893 : Forces 13 101 12 [1,0,6,8,11,9,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step232894 : Forces 13 101 12 [1,0,6,8,0,9,11,4,0,7,3,2] [] Required := by
  refine priced 10000 [(926,p 0x326250252722314818a3122082),(185,p 0x32625025271a314814a3122082),(1667,p 0x14a50a1082)] ?_
  decide +kernel

theorem step232895 : Forces 13 101 12 [1,0,6,8,0,9,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step152391 : Forces 13 101 11 [1,0,6,8,0,9,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step232891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232892⟩, True.intro⟩, True.intro⟩, step232893⟩, True.intro⟩, step232894⟩, True.intro⟩, step232895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89556 : Forces 13 101 10 [1,0,6,8,0,9,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152391
  decide +kernel

theorem step89557 : Forces 13 101 10 [1,0,6,8,0,0,9,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98940949c89e314814a3122082),(1667,p 0xd14a50a1082),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step89558 : Forces 13 101 10 [1,0,6,8,0,0,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a2394814a3162882),(1,p 0x1344f18a4122082),(1,p 0x113cd14a40e1882)] ?_
  decide +kernel

theorem step43083 : Forces 13 101 9 [1,0,6,8,0,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89554⟩, True.intro⟩, True.intro⟩, step89555⟩, step89556⟩, step89557⟩, True.intro⟩, step89558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89559 : Forces 13 101 10 [1,0,6,0,8,0,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step89560 : Forces 13 101 10 [1,9,6,0,8,0,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step89561 : Forces 13 101 10 [1,0,6,9,8,0,0,4,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc989413448314318818c3162882),(556,p 0x1118c60a1082),(555,p 0x22318c)] ?_
  decide +kernel

theorem step232896 : Forces 13 101 12 [1,0,6,0,8,9,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step232897 : Forces 13 101 12 [1,11,6,0,8,9,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step232898 : Forces 13 101 12 [1,0,6,11,8,9,0,4,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step393725 : Forces 13 101 14 [1,0,6,0,8,9,11,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step393726 : Forces 13 101 14 [1,13,6,0,8,9,11,4,0,7,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step427948 : Forces 13 101 15 [1,0,6,13,8,9,11,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step427949 : Forces 13 101 15 [1,14,6,13,8,9,11,4,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 15 ?_
  decide +kernel

theorem step427950 : Forces 13 101 15 [1,0,6,13,8,9,11,4,14,7,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step393727 : Forces 13 101 14 [1,0,6,13,8,9,11,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step427948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step427949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393728 : Forces 13 101 14 [1,0,6,0,8,9,11,4,13,7,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step327709 : Forces 13 101 13 [1,0,6,0,8,9,11,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step393725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393726⟩, True.intro⟩, step393727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232899 : Forces 13 101 12 [1,0,6,0,8,9,11,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step327709
  decide +kernel

theorem step232900 : Forces 13 101 12 [1,0,6,0,8,9,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step152392 : Forces 13 101 11 [1,0,6,0,8,9,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step232896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232897⟩, True.intro⟩, step232898⟩, True.intro⟩, True.intro⟩, step232899⟩, True.intro⟩, step232900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89562 : Forces 13 101 10 [1,0,6,0,8,9,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152392
  decide +kernel

theorem step232901 : Forces 13 101 12 [1,0,6,0,8,0,9,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step232902 : Forces 13 101 12 [1,11,6,0,8,0,9,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step232903 : Forces 13 101 12 [1,0,6,11,8,0,9,4,0,7,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step427951 : Forces 13 101 15 [1,0,6,0,8,11,9,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step427952 : Forces 13 101 15 [1,14,6,0,8,11,9,4,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step427953 : Forces 13 101 15 [1,0,6,14,8,11,9,4,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step427954 : Forces 13 101 15 [1,0,6,0,8,11,9,4,14,7,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step393729 : Forces 13 101 14 [1,0,6,0,8,11,9,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step427951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step427952⟩, True.intro⟩, step427953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327710 : Forces 13 101 13 [1,0,6,0,8,11,9,4,0,7,3,2] [] Required := by
  refine advance 6 8 ?_ step393729
  decide +kernel

theorem step232904 : Forces 13 101 12 [1,0,6,0,8,11,9,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step327710
  decide +kernel

theorem step232905 : Forces 13 101 12 [1,0,6,0,8,0,9,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step152393 : Forces 13 101 11 [1,0,6,0,8,0,9,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step232901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232902⟩, True.intro⟩, step232903⟩, True.intro⟩, step232904⟩, True.intro⟩, True.intro⟩, step232905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89563 : Forces 13 101 10 [1,0,6,0,8,0,9,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152393
  decide +kernel

theorem step89564 : Forces 13 101 10 [1,0,6,0,8,0,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step43084 : Forces 13 101 9 [1,0,6,0,8,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89560⟩, True.intro⟩, step89561⟩, True.intro⟩, step89562⟩, step89563⟩, True.intro⟩, step89564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89565 : Forces 13 101 10 [1,0,6,0,0,8,0,4,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step89566 : Forces 13 101 10 [1,9,6,0,0,8,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step232906 : Forces 13 101 12 [1,0,6,9,0,8,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step232907 : Forces 13 101 12 [1,11,6,9,0,8,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step393730 : Forces 13 101 14 [1,0,6,9,11,8,0,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step393731 : Forces 13 101 14 [1,13,6,9,11,8,0,4,0,7,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427955 : Forces 13 101 15 [1,0,6,9,11,8,13,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step427956 : Forces 13 101 15 [1,14,6,9,11,8,13,4,0,7,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step427957 : Forces 13 101 15 [1,0,6,9,11,8,13,4,14,7,3,2] [] Required := by
  refine collision 2 5 8 12 26 ?_
  decide +kernel

theorem step393732 : Forces 13 101 14 [1,0,6,9,11,8,13,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step427955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step427956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393733 : Forces 13 101 14 [1,0,6,9,11,8,0,4,13,7,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step327711 : Forces 13 101 13 [1,0,6,9,11,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step393730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393732⟩, True.intro⟩, step393733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232908 : Forces 13 101 12 [1,0,6,9,11,8,0,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step327711
  decide +kernel

theorem step232909 : Forces 13 101 12 [1,0,6,9,0,8,11,4,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step232910 : Forces 13 101 12 [1,0,6,9,0,8,0,4,11,7,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step152394 : Forces 13 101 11 [1,0,6,9,0,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step232906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232907⟩, True.intro⟩, True.intro⟩, step232908⟩, True.intro⟩, step232909⟩, True.intro⟩, step232910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89567 : Forces 13 101 10 [1,0,6,9,0,8,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152394
  decide +kernel

theorem step232911 : Forces 13 101 12 [1,0,6,0,9,8,0,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step232912 : Forces 13 101 12 [1,11,6,0,9,8,0,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step232913 : Forces 13 101 12 [1,0,6,11,9,8,0,4,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step393734 : Forces 13 101 14 [1,0,6,0,9,8,11,4,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step393735 : Forces 13 101 14 [1,13,6,0,9,8,11,4,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step393736 : Forces 13 101 14 [1,0,6,13,9,8,11,4,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step393737 : Forces 13 101 14 [1,0,6,0,9,8,11,4,13,7,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step327712 : Forces 13 101 13 [1,0,6,0,9,8,11,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step393734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step393735⟩, True.intro⟩, step393736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232914 : Forces 13 101 12 [1,0,6,0,9,8,11,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step327712
  decide +kernel

theorem step232915 : Forces 13 101 12 [1,0,6,0,9,8,0,4,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step152395 : Forces 13 101 11 [1,0,6,0,9,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step232911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232912⟩, True.intro⟩, step232913⟩, True.intro⟩, True.intro⟩, step232914⟩, True.intro⟩, step232915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89568 : Forces 13 101 10 [1,0,6,0,9,8,0,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152395
  decide +kernel

theorem step232916 : Forces 13 101 12 [1,0,6,0,0,8,9,4,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step232917 : Forces 13 101 12 [1,11,6,0,0,8,9,4,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step232918 : Forces 13 101 12 [1,0,6,11,0,8,9,4,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step427958 : Forces 13 101 15 [1,0,6,0,11,8,9,4,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step427959 : Forces 13 101 15 [1,14,6,0,11,8,9,4,0,7,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step442862 : Forces 13 101 16 [1,0,6,14,11,8,9,4,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step442863 : Forces 13 101 16 [1,15,6,14,11,8,9,4,0,7,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442864 : Forces 13 101 16 [1,0,6,14,11,8,9,4,15,7,3,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step427960 : Forces 13 101 15 [1,0,6,14,11,8,9,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step442862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step442863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427961 : Forces 13 101 15 [1,0,6,0,11,8,9,4,14,7,3,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step393738 : Forces 13 101 14 [1,0,6,0,11,8,9,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step427958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step427959⟩, True.intro⟩, step427960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327713 : Forces 13 101 13 [1,0,6,0,11,8,9,4,0,7,3,2] [] Required := by
  refine advance 6 8 ?_ step393738
  decide +kernel

theorem step232919 : Forces 13 101 12 [1,0,6,0,11,8,9,4,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step327713
  decide +kernel

theorem step232920 : Forces 13 101 12 [1,0,6,0,0,8,9,4,11,7,3,2] [] Required := by
  refine collision 5 8 8 11 21 ?_
  decide +kernel

theorem step152396 : Forces 13 101 11 [1,0,6,0,0,8,9,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step232916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step232917⟩, True.intro⟩, step232918⟩, step232919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89569 : Forces 13 101 10 [1,0,6,0,0,8,9,4,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step152396
  decide +kernel

theorem step89570 : Forces 13 101 10 [1,0,6,0,0,8,0,4,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step43085 : Forces 13 101 9 [1,0,6,0,0,8,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step89565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89566⟩, True.intro⟩, step89567⟩, step89568⟩, True.intro⟩, step89569⟩, True.intro⟩, step89570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43086 : Forces 13 101 9 [1,0,6,0,0,0,8,4,0,7,3,2] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step43087 : Forces 13 101 9 [1,0,6,0,0,0,0,4,8,7,3,2] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step19309 : Forces 13 101 8 [1,0,6,0,0,0,0,4,0,7,3,2] [] Required := by
  refine splitGap ?_ step43081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43082⟩, True.intro⟩, step43083⟩, step43084⟩, step43085⟩, step43086⟩, True.intro⟩, step43087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19310 : Forces 13 101 8 [1,0,0,6,0,0,0,4,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step89571 : Forces 13 101 10 [1,7,0,6,0,0,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step152397 : Forces 13 101 11 [1,7,9,6,0,0,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step152398 : Forces 13 101 11 [1,7,9,6,10,0,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step232921 : Forces 13 101 12 [1,7,9,6,0,10,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step232922 : Forces 13 101 12 [1,7,9,6,11,10,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step232923 : Forces 13 101 12 [1,7,9,6,0,10,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step232924 : Forces 13 101 12 [1,7,9,6,0,10,0,4,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step232925 : Forces 13 101 12 [1,7,9,6,0,10,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152399 : Forces 13 101 11 [1,7,9,6,0,10,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232922⟩, True.intro⟩, step232923⟩, True.intro⟩, step232924⟩, step232925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152400 : Forces 13 101 11 [1,7,9,6,0,0,10,4,0,0,3,2] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step232926 : Forces 13 101 12 [1,7,9,6,0,0,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step232927 : Forces 13 101 12 [1,7,9,6,11,0,0,4,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step327714 : Forces 13 101 13 [1,7,9,6,0,11,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step327715 : Forces 13 101 13 [1,7,9,6,12,11,0,4,10,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step327716 : Forces 13 101 13 [1,7,9,6,0,11,12,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step327717 : Forces 13 101 13 [1,7,9,6,0,11,0,4,10,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step232928 : Forces 13 101 12 [1,7,9,6,0,11,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step327714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step327715⟩, True.intro⟩, step327716⟩, True.intro⟩, True.intro⟩, step327717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232929 : Forces 13 101 12 [1,7,9,6,0,0,11,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step232930 : Forces 13 101 12 [1,7,9,6,0,0,0,4,10,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152401 : Forces 13 101 11 [1,7,9,6,0,0,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232927⟩, step232928⟩, step232929⟩, True.intro⟩, True.intro⟩, step232930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152402 : Forces 13 101 11 [1,7,9,6,0,0,0,4,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89572 : Forces 13 101 10 [1,7,9,6,0,0,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152398⟩, step152399⟩, step152400⟩, True.intro⟩, step152401⟩, step152402⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
