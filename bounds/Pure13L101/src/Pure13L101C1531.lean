import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41858 : Forces 13 101 9 [1,0,4,0,6,0,0,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step147742 : Forces 13 101 11 [1,8,4,0,6,0,0,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step147743 : Forces 13 101 11 [1,8,4,10,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step225633 : Forces 13 101 12 [1,8,4,0,6,10,0,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step225634 : Forces 13 101 12 [1,8,4,11,6,10,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step424486 : Forces 13 101 15 [1,8,4,0,6,10,11,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424487 : Forces 13 101 15 [1,8,4,14,6,10,11,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step424488 : Forces 13 101 15 [1,8,4,0,6,10,11,14,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step424489 : Forces 13 101 15 [1,8,4,0,6,10,11,0,7,14,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step387637 : Forces 13 101 14 [1,8,4,0,6,10,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step424486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424488⟩, True.intro⟩, step424489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318739 : Forces 13 101 13 [1,8,4,0,6,10,11,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387637
  decide +kernel

theorem step225635 : Forces 13 101 12 [1,8,4,0,6,10,11,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318739
  decide +kernel

theorem step424490 : Forces 13 101 15 [1,8,4,0,6,10,0,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424491 : Forces 13 101 15 [1,8,4,14,6,10,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441481 : Forces 13 101 16 [1,8,4,0,6,10,14,11,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441482 : Forces 13 101 16 [1,8,4,15,6,10,14,11,7,0,3,2] [] Required := by
  refine collision 2 5 6 8 25 ?_
  decide +kernel

theorem step441483 : Forces 13 101 16 [1,8,4,0,6,10,14,11,7,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step424492 : Forces 13 101 15 [1,8,4,0,6,10,14,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step441481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424493 : Forces 13 101 15 [1,8,4,0,6,10,0,11,7,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step387638 : Forces 13 101 14 [1,8,4,0,6,10,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step424490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424491⟩, True.intro⟩, True.intro⟩, step424492⟩, True.intro⟩, True.intro⟩, step424493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318740 : Forces 13 101 13 [1,8,4,0,6,10,0,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387638
  decide +kernel

theorem step225636 : Forces 13 101 12 [1,8,4,0,6,10,0,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318740
  decide +kernel

theorem step225637 : Forces 13 101 12 [1,8,4,0,6,10,0,0,7,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step147744 : Forces 13 101 11 [1,8,4,0,6,10,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225634⟩, True.intro⟩, True.intro⟩, step225635⟩, step225636⟩, True.intro⟩, step225637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225638 : Forces 13 101 12 [1,8,4,0,6,0,10,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225639 : Forces 13 101 12 [1,8,4,11,6,0,10,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step424494 : Forces 13 101 15 [1,8,4,0,6,11,10,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424495 : Forces 13 101 15 [1,8,4,14,6,11,10,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step424496 : Forces 13 101 15 [1,8,4,0,6,11,10,14,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step424497 : Forces 13 101 15 [1,8,4,0,6,11,10,0,7,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387639 : Forces 13 101 14 [1,8,4,0,6,11,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step424494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424496⟩, True.intro⟩, step424497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318741 : Forces 13 101 13 [1,8,4,0,6,11,10,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387639
  decide +kernel

theorem step225640 : Forces 13 101 12 [1,8,4,0,6,11,10,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318741
  decide +kernel

theorem step424498 : Forces 13 101 15 [1,8,4,0,6,0,10,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424499 : Forces 13 101 15 [1,8,4,14,6,0,10,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441484 : Forces 13 101 16 [1,8,4,0,6,14,10,11,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441485 : Forces 13 101 16 [1,8,4,15,6,14,10,11,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step441486 : Forces 13 101 16 [1,8,4,0,6,14,10,11,7,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424500 : Forces 13 101 15 [1,8,4,0,6,14,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step441484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424501 : Forces 13 101 15 [1,8,4,0,6,0,10,11,7,14,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step387640 : Forces 13 101 14 [1,8,4,0,6,0,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step424498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424499⟩, True.intro⟩, step424500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318742 : Forces 13 101 13 [1,8,4,0,6,0,10,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387640
  decide +kernel

theorem step225641 : Forces 13 101 12 [1,8,4,0,6,0,10,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318742
  decide +kernel

theorem step225642 : Forces 13 101 12 [1,8,4,0,6,0,10,0,7,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step147745 : Forces 13 101 11 [1,8,4,0,6,0,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225639⟩, True.intro⟩, step225640⟩, True.intro⟩, step225641⟩, True.intro⟩, step225642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225643 : Forces 13 101 12 [1,8,4,0,6,0,0,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step225644 : Forces 13 101 12 [1,8,4,11,6,0,0,10,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step225645 : Forces 13 101 12 [1,8,4,0,6,11,0,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step424502 : Forces 13 101 15 [1,8,4,0,6,0,11,10,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step441487 : Forces 13 101 16 [1,8,4,14,6,0,11,10,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step441488 : Forces 13 101 16 [1,8,4,14,6,15,11,10,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step441489 : Forces 13 101 16 [1,8,4,14,6,0,11,10,7,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step424503 : Forces 13 101 15 [1,8,4,14,6,0,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step441487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441490 : Forces 13 101 16 [1,8,4,0,6,14,11,10,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441491 : Forces 13 101 16 [1,8,4,15,6,14,11,10,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step441492 : Forces 13 101 16 [1,8,4,0,6,14,11,10,7,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424504 : Forces 13 101 15 [1,8,4,0,6,14,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step441490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424505 : Forces 13 101 15 [1,8,4,0,6,0,11,10,7,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387641 : Forces 13 101 14 [1,8,4,0,6,0,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step424502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424503⟩, True.intro⟩, step424504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318743 : Forces 13 101 13 [1,8,4,0,6,0,11,10,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387641
  decide +kernel

theorem step225646 : Forces 13 101 12 [1,8,4,0,6,0,11,10,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318743
  decide +kernel

theorem step225647 : Forces 13 101 12 [1,8,4,0,6,0,0,10,7,11,3,2] [] Required := by
  refine priced 10000 [(2500,p 0x44d18c5162106),(833,p 0x113463142108),(1667,p 0x4463182108)] ?_
  decide +kernel

theorem step147746 : Forces 13 101 11 [1,8,4,0,6,0,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step225643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225644⟩, True.intro⟩, step225645⟩, step225646⟩, True.intro⟩, True.intro⟩, step225647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147747 : Forces 13 101 11 [1,8,4,0,6,0,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86387 : Forces 13 101 10 [1,8,4,0,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step147742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147743⟩, True.intro⟩, step147744⟩, step147745⟩, step147746⟩, True.intro⟩, step147747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41859 : Forces 13 101 9 [1,8,4,0,6,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86387
  decide +kernel

theorem step41860 : Forces 13 101 9 [1,0,4,8,6,0,0,0,7,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x3262926534c8314398818c31a3082),(2,p 0x3262926534c8314398818c3162882),(1,p 0x193149329a6398a1cc4162882),(2,p 0x1931492a99e398a18c4162882)] ?_
  decide +kernel

theorem step86388 : Forces 13 101 10 [1,0,4,0,6,8,0,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step86389 : Forces 13 101 10 [1,9,4,0,6,8,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step86390 : Forces 13 101 10 [1,0,4,9,6,8,0,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step147748 : Forces 13 101 11 [1,0,4,0,6,8,9,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147749 : Forces 13 101 11 [1,10,4,0,6,8,9,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147750 : Forces 13 101 11 [1,0,4,10,6,8,9,0,7,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step147751 : Forces 13 101 11 [1,0,4,0,6,8,9,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step147752 : Forces 13 101 11 [1,0,4,0,6,8,9,0,7,10,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step86391 : Forces 13 101 10 [1,0,4,0,6,8,9,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step147748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147749⟩, True.intro⟩, step147750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147751⟩, True.intro⟩, step147752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147753 : Forces 13 101 11 [1,0,4,0,6,8,0,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step147754 : Forces 13 101 11 [1,10,4,0,6,8,0,9,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147755 : Forces 13 101 11 [1,0,4,10,6,8,0,9,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step225648 : Forces 13 101 12 [1,0,4,0,6,8,10,9,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225649 : Forces 13 101 12 [1,11,4,0,6,8,10,9,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step225650 : Forces 13 101 12 [1,0,4,11,6,8,10,9,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step225651 : Forces 13 101 12 [1,0,4,0,6,8,10,9,7,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step147756 : Forces 13 101 11 [1,0,4,0,6,8,10,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step225648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225649⟩, True.intro⟩, step225650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147757 : Forces 13 101 11 [1,0,4,0,6,8,0,9,7,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86392 : Forces 13 101 10 [1,0,4,0,6,8,0,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step147753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147754⟩, True.intro⟩, step147755⟩, True.intro⟩, True.intro⟩, step147756⟩, True.intro⟩, True.intro⟩, step147757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86393 : Forces 13 101 10 [1,0,4,0,6,8,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step41861 : Forces 13 101 9 [1,0,4,0,6,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86389⟩, True.intro⟩, step86390⟩, True.intro⟩, True.intro⟩, step86391⟩, step86392⟩, True.intro⟩, step86393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86394 : Forces 13 101 10 [1,0,4,0,6,0,8,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step225652 : Forces 13 101 12 [1,9,4,0,6,0,8,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225653 : Forces 13 101 12 [1,9,4,11,6,0,8,0,7,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step318744 : Forces 13 101 13 [1,9,4,0,6,11,8,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318745 : Forces 13 101 13 [1,9,4,12,6,11,8,0,7,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step318746 : Forces 13 101 13 [1,9,4,0,6,11,8,12,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step318747 : Forces 13 101 13 [1,9,4,0,6,11,8,0,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225654 : Forces 13 101 12 [1,9,4,0,6,11,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step318744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318746⟩, True.intro⟩, step318747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318748 : Forces 13 101 13 [1,9,4,0,6,0,8,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318749 : Forces 13 101 13 [1,9,4,12,6,0,8,11,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step318750 : Forces 13 101 13 [1,9,4,0,6,12,8,11,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step318751 : Forces 13 101 13 [1,9,4,0,6,0,8,11,7,12,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step225655 : Forces 13 101 12 [1,9,4,0,6,0,8,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step318748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318749⟩, True.intro⟩, step318750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225656 : Forces 13 101 12 [1,9,4,0,6,0,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147758 : Forces 13 101 11 [1,9,4,0,6,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225653⟩, True.intro⟩, step225654⟩, True.intro⟩, step225655⟩, True.intro⟩, step225656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86395 : Forces 13 101 10 [1,9,4,0,6,0,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147758
  decide +kernel

theorem step86396 : Forces 13 101 10 [1,0,4,9,6,0,8,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e4c831439881cc3162882),(1,p 0x19314932520e447314398818c3162882),(3,p 0x193149264a0e447314318818c3162882)] ?_
  decide +kernel

theorem step147759 : Forces 13 101 11 [1,0,4,0,6,9,8,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147760 : Forces 13 101 11 [1,10,4,0,6,9,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step147761 : Forces 13 101 11 [1,0,4,10,6,9,8,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step147762 : Forces 13 101 11 [1,0,4,0,6,9,8,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step147763 : Forces 13 101 11 [1,0,4,0,6,9,8,0,7,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86397 : Forces 13 101 10 [1,0,4,0,6,9,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step147759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147760⟩, True.intro⟩, step147761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147762⟩, True.intro⟩, step147763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147764 : Forces 13 101 11 [1,0,4,0,6,0,8,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step318752 : Forces 13 101 13 [1,10,4,0,6,0,8,9,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318753 : Forces 13 101 13 [1,10,4,12,6,0,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step387642 : Forces 13 101 14 [1,10,4,0,6,12,8,9,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step387643 : Forces 13 101 14 [1,10,4,13,6,12,8,9,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step387644 : Forces 13 101 14 [1,10,4,0,6,12,8,9,7,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step318754 : Forces 13 101 13 [1,10,4,0,6,12,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step387642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318755 : Forces 13 101 13 [1,10,4,0,6,0,8,9,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225657 : Forces 13 101 12 [1,10,4,0,6,0,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step318752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318753⟩, True.intro⟩, step318754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147765 : Forces 13 101 11 [1,10,4,0,6,0,8,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225657
  decide +kernel

theorem step147766 : Forces 13 101 11 [1,0,4,10,6,0,8,9,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step147767 : Forces 13 101 11 [1,0,4,0,6,10,8,9,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step147768 : Forces 13 101 11 [1,0,4,0,6,0,8,9,7,10,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step86398 : Forces 13 101 10 [1,0,4,0,6,0,8,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step147764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147765⟩, True.intro⟩, step147766⟩, True.intro⟩, step147767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86399 : Forces 13 101 10 [1,0,4,0,6,0,8,0,7,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41862 : Forces 13 101 9 [1,0,4,0,6,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86395⟩, True.intro⟩, step86396⟩, True.intro⟩, step86397⟩, True.intro⟩, step86398⟩, True.intro⟩, step86399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86400 : Forces 13 101 10 [1,0,4,0,6,0,0,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step225658 : Forces 13 101 12 [1,9,4,0,6,0,0,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step225659 : Forces 13 101 12 [1,9,4,11,6,0,0,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step318756 : Forces 13 101 13 [1,9,4,0,6,11,0,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318757 : Forces 13 101 13 [1,9,4,12,6,11,0,8,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448343 : Forces 13 101 17 [1,9,4,0,6,11,12,8,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448344 : Forces 13 101 17 [1,9,4,16,6,11,12,8,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step448345 : Forces 13 101 17 [1,9,4,0,6,11,12,8,7,16,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step441493 : Forces 13 101 16 [1,9,4,0,6,11,12,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step448343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424506 : Forces 13 101 15 [1,9,4,0,6,11,12,8,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441493
  decide +kernel

theorem step387645 : Forces 13 101 14 [1,9,4,0,6,11,12,8,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424506
  decide +kernel

theorem step318758 : Forces 13 101 13 [1,9,4,0,6,11,12,8,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387645
  decide +kernel

theorem step318759 : Forces 13 101 13 [1,9,4,0,6,11,0,8,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225660 : Forces 13 101 12 [1,9,4,0,6,11,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step318756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318757⟩, True.intro⟩, True.intro⟩, step318758⟩, True.intro⟩, True.intro⟩, step318759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318760 : Forces 13 101 13 [1,9,4,0,6,0,11,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318761 : Forces 13 101 13 [1,9,4,12,6,0,11,8,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step448346 : Forces 13 101 17 [1,9,4,0,6,12,11,8,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448347 : Forces 13 101 17 [1,9,4,16,6,12,11,8,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step448348 : Forces 13 101 17 [1,9,4,0,6,12,11,8,7,16,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step441494 : Forces 13 101 16 [1,9,4,0,6,12,11,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step448346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424507 : Forces 13 101 15 [1,9,4,0,6,12,11,8,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441494
  decide +kernel

theorem step387646 : Forces 13 101 14 [1,9,4,0,6,12,11,8,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424507
  decide +kernel

theorem step318762 : Forces 13 101 13 [1,9,4,0,6,12,11,8,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387646
  decide +kernel

theorem step318763 : Forces 13 101 13 [1,9,4,0,6,0,11,8,7,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step225661 : Forces 13 101 12 [1,9,4,0,6,0,11,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step318760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318761⟩, True.intro⟩, step318762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225662 : Forces 13 101 12 [1,9,4,0,6,0,0,8,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147769 : Forces 13 101 11 [1,9,4,0,6,0,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step225658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225659⟩, True.intro⟩, step225660⟩, step225661⟩, True.intro⟩, True.intro⟩, step225662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86401 : Forces 13 101 10 [1,9,4,0,6,0,0,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147769
  decide +kernel

theorem step86402 : Forces 13 101 10 [1,0,4,9,6,0,0,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step86403 : Forces 13 101 10 [1,0,4,0,6,9,0,8,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step147770 : Forces 13 101 11 [1,0,4,0,6,0,9,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step147771 : Forces 13 101 11 [1,10,4,0,6,0,9,8,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step147772 : Forces 13 101 11 [1,0,4,10,6,0,9,8,7,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xc98a48c520528e4c8314398818c3162882),(312,p 0x64c5245a904c8314398818c3162882),(625,p 0x326292294822398a18c4162882)] ?_
  decide +kernel

theorem step225663 : Forces 13 101 12 [1,0,4,0,6,10,9,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225664 : Forces 13 101 12 [1,11,4,0,6,10,9,8,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step225665 : Forces 13 101 12 [1,0,4,11,6,10,9,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step225666 : Forces 13 101 12 [1,0,4,0,6,10,9,8,7,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step147773 : Forces 13 101 11 [1,0,4,0,6,10,9,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step225663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225664⟩, True.intro⟩, step225665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147774 : Forces 13 101 11 [1,0,4,0,6,0,9,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86404 : Forces 13 101 10 [1,0,4,0,6,0,9,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step147770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147771⟩, True.intro⟩, step147772⟩, True.intro⟩, step147773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86405 : Forces 13 101 10 [1,0,4,0,6,0,0,8,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step41863 : Forces 13 101 9 [1,0,4,0,6,0,0,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step86400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86401⟩, True.intro⟩, step86402⟩, True.intro⟩, step86403⟩, step86404⟩, True.intro⟩, True.intro⟩, step86405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41864 : Forces 13 101 9 [1,0,4,0,6,0,0,0,7,8,3,2] [] Required := by
  refine priced 10002 [(179,p 0xcaa78e628d1883162882),(357,p 0xaa678e628d18830e1882),(893,p 0xaa678e628b14830e1882),(357,p 0x9a278e628b14830e1882),(178,p 0x2689e318a14840e1882),(357,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step19031 : Forces 13 101 8 [1,0,4,0,6,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step41858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41859⟩, True.intro⟩, step41860⟩, True.intro⟩, step41861⟩, step41862⟩, step41863⟩, True.intro⟩, step41864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41865 : Forces 13 101 9 [1,0,4,0,6,0,0,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step41866 : Forces 13 101 9 [1,8,4,0,6,0,0,0,0,7,3,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step41867 : Forces 13 101 9 [1,0,4,8,6,0,0,0,0,7,3,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step86406 : Forces 13 101 10 [1,0,4,0,6,8,0,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step86407 : Forces 13 101 10 [1,9,4,0,6,8,0,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86408 : Forces 13 101 10 [1,0,4,9,6,8,0,0,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x6594c939841ca1ce4162882),(1,p 0x329a641cc1ce5122082),(1,p 0x134d11ce60e1882)] ?_
  decide +kernel

theorem step86409 : Forces 13 101 10 [1,0,4,0,6,8,9,0,0,7,3,2] [] Required := by
  refine priced 10001 [(833,p 0x653210710830d14830e1882),(834,p 0x653210710830b14830e1882),(833,p 0x2a890838b10830e1882),(1667,p 0x4210)] ?_
  decide +kernel

theorem step225667 : Forces 13 101 12 [1,0,4,0,6,8,0,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step225668 : Forces 13 101 12 [1,11,4,0,6,8,0,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225669 : Forces 13 101 12 [1,0,4,11,6,8,0,9,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step387647 : Forces 13 101 14 [1,0,4,0,6,8,11,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387648 : Forces 13 101 14 [1,13,4,0,6,8,11,9,0,7,3,2] [] Required := by
  refine collision 0 2 4 6 14 ?_
  decide +kernel

theorem step387649 : Forces 13 101 14 [1,0,4,13,6,8,11,9,0,7,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step387650 : Forces 13 101 14 [1,0,4,0,6,8,11,9,13,7,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step318764 : Forces 13 101 13 [1,0,4,0,6,8,11,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step387647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387648⟩, True.intro⟩, step387649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225670 : Forces 13 101 12 [1,0,4,0,6,8,11,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318764
  decide +kernel

theorem step225671 : Forces 13 101 12 [1,0,4,0,6,8,0,9,11,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x1120e610728d1883122082),(1,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step147775 : Forces 13 101 11 [1,0,4,0,6,8,0,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step225667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225668⟩, True.intro⟩, step225669⟩, True.intro⟩, True.intro⟩, step225670⟩, True.intro⟩, step225671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86410 : Forces 13 101 10 [1,0,4,0,6,8,0,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147775
  decide +kernel

theorem step86411 : Forces 13 101 10 [1,0,4,0,6,8,0,0,9,7,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step41868 : Forces 13 101 9 [1,0,4,0,6,8,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step86406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86407⟩, True.intro⟩, step86408⟩, True.intro⟩, True.intro⟩, step86409⟩, step86410⟩, step86411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86412 : Forces 13 101 10 [1,0,4,0,6,0,8,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step86413 : Forces 13 101 10 [1,9,4,0,6,0,8,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86414 : Forces 13 101 10 [1,0,4,9,6,0,8,0,0,7,3,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2620e4c8314398818c3162882),(416,p 0x3299083911cc50e1882),(1250,p 0x2a890838f18c50e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step86415 : Forces 13 101 10 [1,0,4,0,6,9,8,0,0,7,3,2] [] Required := by
  refine priced 10001 [(833,p 0x653210710830d14830e1882),(834,p 0x653210710830b14830e1882),(833,p 0x2a890838b10830e1882),(1667,p 0x4210)] ?_
  decide +kernel

theorem step225672 : Forces 13 101 12 [1,0,4,0,6,0,8,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step225673 : Forces 13 101 12 [1,11,4,0,6,0,8,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225674 : Forces 13 101 12 [1,0,4,11,6,0,8,9,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225675 : Forces 13 101 12 [1,0,4,0,6,11,8,9,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step225676 : Forces 13 101 12 [1,0,4,0,6,0,8,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step147776 : Forces 13 101 11 [1,0,4,0,6,0,8,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step225672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225673⟩, True.intro⟩, step225674⟩, True.intro⟩, step225675⟩, True.intro⟩, True.intro⟩, step225676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86416 : Forces 13 101 10 [1,0,4,0,6,0,8,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147776
  decide +kernel

theorem step86417 : Forces 13 101 10 [1,0,4,0,6,0,8,0,9,7,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41869 : Forces 13 101 9 [1,0,4,0,6,0,8,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step86412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86413⟩, True.intro⟩, step86414⟩, True.intro⟩, step86415⟩, True.intro⟩, step86416⟩, step86417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86418 : Forces 13 101 10 [1,0,4,0,6,0,0,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step86419 : Forces 13 101 10 [1,9,4,0,6,0,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86420 : Forces 13 101 10 [1,0,4,9,6,0,0,8,0,7,3,2] [] Required := by
  refine priced 8 [(1,p 0xc989411447314318818c3162882),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step225677 : Forces 13 101 12 [1,0,4,0,6,9,0,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step225678 : Forces 13 101 12 [1,11,4,0,6,9,0,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225679 : Forces 13 101 12 [1,0,4,11,6,9,0,8,0,7,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step387651 : Forces 13 101 14 [1,0,4,0,6,9,11,8,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387652 : Forces 13 101 14 [1,13,4,0,6,9,11,8,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step387653 : Forces 13 101 14 [1,0,4,13,6,9,11,8,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387654 : Forces 13 101 14 [1,0,4,0,6,9,11,8,13,7,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step318765 : Forces 13 101 13 [1,0,4,0,6,9,11,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step387651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387652⟩, True.intro⟩, step387653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225680 : Forces 13 101 12 [1,0,4,0,6,9,11,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318765
  decide +kernel

theorem step225681 : Forces 13 101 12 [1,0,4,0,6,9,0,8,11,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x1120e610728d1883122082),(1,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step147777 : Forces 13 101 11 [1,0,4,0,6,9,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step225677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225678⟩, True.intro⟩, step225679⟩, True.intro⟩, True.intro⟩, step225680⟩, True.intro⟩, step225681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86421 : Forces 13 101 10 [1,0,4,0,6,9,0,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147777
  decide +kernel

theorem step225682 : Forces 13 101 12 [1,0,4,0,6,0,9,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step225683 : Forces 13 101 12 [1,11,4,0,6,0,9,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225684 : Forces 13 101 12 [1,0,4,11,6,0,9,8,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225685 : Forces 13 101 12 [1,0,4,0,6,11,9,8,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step225686 : Forces 13 101 12 [1,0,4,0,6,0,9,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step147778 : Forces 13 101 11 [1,0,4,0,6,0,9,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step225682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225683⟩, True.intro⟩, step225684⟩, True.intro⟩, step225685⟩, True.intro⟩, True.intro⟩, step225686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86422 : Forces 13 101 10 [1,0,4,0,6,0,9,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step147778
  decide +kernel

theorem step86423 : Forces 13 101 10 [1,0,4,0,6,0,0,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step41870 : Forces 13 101 9 [1,0,4,0,6,0,0,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step86418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86419⟩, True.intro⟩, step86420⟩, True.intro⟩, step86421⟩, step86422⟩, True.intro⟩, step86423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41871 : Forces 13 101 9 [1,0,4,0,6,0,0,0,8,7,3,2] [] Required := by
  refine priced 10002 [(179,p 0xcaa78e628d1883162882),(357,p 0xaa678e628d18830e1882),(893,p 0xaa678e628b14830e1882),(357,p 0x9a278e628b14830e1882),(178,p 0x2689e318a14840e1882),(357,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step19032 : Forces 13 101 8 [1,0,4,0,6,0,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step41865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41866⟩, True.intro⟩, step41867⟩, True.intro⟩, step41868⟩, step41869⟩, step41870⟩, step41871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19033 : Forces 13 101 8 [1,0,4,0,0,6,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

end Pure13L101
