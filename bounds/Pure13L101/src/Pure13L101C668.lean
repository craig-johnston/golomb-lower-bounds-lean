import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30677 : Forces 13 101 9 [1,0,6,0,4,0,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step119672 : Forces 13 101 11 [1,8,6,0,4,0,7,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step119673 : Forces 13 101 11 [1,8,6,10,4,0,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step119674 : Forces 13 101 11 [1,8,6,0,4,10,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step190512 : Forces 13 101 12 [1,8,6,0,4,0,7,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190513 : Forces 13 101 12 [1,8,6,11,4,0,7,10,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step190514 : Forces 13 101 12 [1,8,6,0,4,11,7,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step278352 : Forces 13 101 13 [1,8,6,0,4,0,7,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278353 : Forces 13 101 13 [1,8,6,12,4,0,7,10,11,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x192d4922398a)] ?_
  decide +kernel

theorem step362641 : Forces 13 101 14 [1,8,6,0,4,12,7,10,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362642 : Forces 13 101 14 [1,8,6,13,4,12,7,10,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step362643 : Forces 13 101 14 [1,8,6,0,4,12,7,10,11,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step278354 : Forces 13 101 13 [1,8,6,0,4,12,7,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step362641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278355 : Forces 13 101 13 [1,8,6,0,4,0,7,10,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190515 : Forces 13 101 12 [1,8,6,0,4,0,7,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step278352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278353⟩, True.intro⟩, step278354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190516 : Forces 13 101 12 [1,8,6,0,4,0,7,10,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step119675 : Forces 13 101 11 [1,8,6,0,4,0,7,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190513⟩, True.intro⟩, step190514⟩, True.intro⟩, True.intro⟩, step190515⟩, step190516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190517 : Forces 13 101 12 [1,8,6,0,4,0,7,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190518 : Forces 13 101 12 [1,8,6,11,4,0,7,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step190519 : Forces 13 101 12 [1,8,6,0,4,11,7,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step278356 : Forces 13 101 13 [1,8,6,0,4,0,7,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278357 : Forces 13 101 13 [1,8,6,12,4,0,7,11,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step362644 : Forces 13 101 14 [1,8,6,0,4,12,7,11,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362645 : Forces 13 101 14 [1,8,6,13,4,12,7,11,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step362646 : Forces 13 101 14 [1,8,6,0,4,12,7,11,10,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278358 : Forces 13 101 13 [1,8,6,0,4,12,7,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step362644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278359 : Forces 13 101 13 [1,8,6,0,4,0,7,11,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190520 : Forces 13 101 12 [1,8,6,0,4,0,7,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step278356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278357⟩, True.intro⟩, step278358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190521 : Forces 13 101 12 [1,8,6,0,4,0,7,0,10,11,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x990838f18c5162906),(1666,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step119676 : Forces 13 101 11 [1,8,6,0,4,0,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190518⟩, True.intro⟩, step190519⟩, True.intro⟩, step190520⟩, True.intro⟩, step190521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119677 : Forces 13 101 11 [1,8,6,0,4,0,7,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step64984 : Forces 13 101 10 [1,8,6,0,4,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119673⟩, True.intro⟩, step119674⟩, True.intro⟩, step119675⟩, step119676⟩, step119677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30678 : Forces 13 101 9 [1,8,6,0,4,0,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64984
  decide +kernel

theorem step30679 : Forces 13 101 9 [1,0,6,8,4,0,7,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step64985 : Forces 13 101 10 [1,0,6,0,4,8,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64986 : Forces 13 101 10 [1,9,6,0,4,8,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step64987 : Forces 13 101 10 [1,0,6,9,4,8,7,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step119678 : Forces 13 101 11 [1,0,6,0,4,8,7,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step119679 : Forces 13 101 11 [1,10,6,0,4,8,7,9,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step119680 : Forces 13 101 11 [1,0,6,10,4,8,7,9,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step119681 : Forces 13 101 11 [1,0,6,0,4,8,7,9,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step119682 : Forces 13 101 11 [1,0,6,0,4,8,7,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64988 : Forces 13 101 10 [1,0,6,0,4,8,7,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119679⟩, True.intro⟩, step119680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119681⟩, step119682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119683 : Forces 13 101 11 [1,0,6,0,4,8,7,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step362647 : Forces 13 101 14 [1,10,6,0,4,8,7,0,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362648 : Forces 13 101 14 [1,10,6,13,4,8,7,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step410938 : Forces 13 101 15 [1,10,6,0,4,8,7,13,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410939 : Forces 13 101 15 [1,10,6,14,4,8,7,13,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step410940 : Forces 13 101 15 [1,10,6,0,4,8,7,13,9,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step362649 : Forces 13 101 14 [1,10,6,0,4,8,7,13,9,0,2,3] [] Required := by
  refine splitGap ?_ step410938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362650 : Forces 13 101 14 [1,10,6,0,4,8,7,0,9,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step278360 : Forces 13 101 13 [1,10,6,0,4,8,7,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step362647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362649⟩, True.intro⟩, step362650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190522 : Forces 13 101 12 [1,10,6,0,4,8,7,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278360
  decide +kernel

theorem step119684 : Forces 13 101 11 [1,10,6,0,4,8,7,0,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step190522
  decide +kernel

theorem step119685 : Forces 13 101 11 [1,0,6,10,4,8,7,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119686 : Forces 13 101 11 [1,0,6,0,4,8,7,10,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step119687 : Forces 13 101 11 [1,0,6,0,4,8,7,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64989 : Forces 13 101 10 [1,0,6,0,4,8,7,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119684⟩, True.intro⟩, step119685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119686⟩, True.intro⟩, step119687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64990 : Forces 13 101 10 [1,0,6,0,4,8,7,0,0,9,2,3] [] Required := by
  refine priced 10 [(2,p 0x653210710830d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30680 : Forces 13 101 9 [1,0,6,0,4,8,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64986⟩, True.intro⟩, step64987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64988⟩, step64989⟩, step64990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64991 : Forces 13 101 10 [1,0,6,0,4,0,7,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step64992 : Forces 13 101 10 [1,9,6,0,4,0,7,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step64993 : Forces 13 101 10 [1,0,6,9,4,0,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step119688 : Forces 13 101 11 [1,0,6,0,4,9,7,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step119689 : Forces 13 101 11 [1,10,6,0,4,9,7,8,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step119690 : Forces 13 101 11 [1,0,6,10,4,9,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step119691 : Forces 13 101 11 [1,0,6,0,4,9,7,8,10,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119692 : Forces 13 101 11 [1,0,6,0,4,9,7,8,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64994 : Forces 13 101 10 [1,0,6,0,4,9,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119689⟩, True.intro⟩, step119690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119691⟩, step119692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119693 : Forces 13 101 11 [1,0,6,0,4,0,7,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step119694 : Forces 13 101 11 [1,10,6,0,4,0,7,8,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step119695 : Forces 13 101 11 [1,0,6,10,4,0,7,8,9,0,2,3] [] Required := by
  refine priced 10002 [(179,p 0xc98a48c520628e4c931439881cc3162882),(714,p 0xc98a48c5205a8e4c8314398818c3162882),(714,p 0x18c60e1882)] ?_
  decide +kernel

theorem step119696 : Forces 13 101 11 [1,0,6,0,4,10,7,8,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119697 : Forces 13 101 11 [1,0,6,0,4,0,7,8,9,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64995 : Forces 13 101 10 [1,0,6,0,4,0,7,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step119693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119694⟩, True.intro⟩, step119695⟩, True.intro⟩, step119696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119698 : Forces 13 101 11 [1,0,6,0,4,0,7,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step119699 : Forces 13 101 11 [1,10,6,0,4,0,7,8,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119700 : Forces 13 101 11 [1,0,6,10,4,0,7,8,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119701 : Forces 13 101 11 [1,0,6,0,4,10,7,8,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step119702 : Forces 13 101 11 [1,0,6,0,4,0,7,8,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64996 : Forces 13 101 10 [1,0,6,0,4,0,7,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step119698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119699⟩, True.intro⟩, step119700⟩, True.intro⟩, step119701⟩, True.intro⟩, True.intro⟩, step119702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30681 : Forces 13 101 9 [1,0,6,0,4,0,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64992⟩, True.intro⟩, step64993⟩, True.intro⟩, step64994⟩, True.intro⟩, True.intro⟩, step64995⟩, step64996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64997 : Forces 13 101 10 [1,0,6,0,4,0,7,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step190523 : Forces 13 101 12 [1,9,6,0,4,0,7,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190524 : Forces 13 101 12 [1,9,6,11,4,0,7,0,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step190525 : Forces 13 101 12 [1,9,6,0,4,11,7,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step278361 : Forces 13 101 13 [1,9,6,0,4,0,7,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278362 : Forces 13 101 13 [1,9,6,12,4,0,7,11,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step278363 : Forces 13 101 13 [1,9,6,0,4,12,7,11,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step278364 : Forces 13 101 13 [1,9,6,0,4,0,7,11,8,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x44731458a41842082102),(1,p 0x111cc5162906)] ?_
  decide +kernel

theorem step190526 : Forces 13 101 12 [1,9,6,0,4,0,7,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step278361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278362⟩, True.intro⟩, step278363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190527 : Forces 13 101 12 [1,9,6,0,4,0,7,0,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119703 : Forces 13 101 11 [1,9,6,0,4,0,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190524⟩, True.intro⟩, step190525⟩, True.intro⟩, step190526⟩, True.intro⟩, step190527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64998 : Forces 13 101 10 [1,9,6,0,4,0,7,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119703
  decide +kernel

theorem step64999 : Forces 13 101 10 [1,0,6,9,4,0,7,0,8,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step119704 : Forces 13 101 11 [1,0,6,0,4,9,7,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119705 : Forces 13 101 11 [1,10,6,0,4,9,7,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step119706 : Forces 13 101 11 [1,0,6,10,4,9,7,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step119707 : Forces 13 101 11 [1,0,6,0,4,9,7,10,8,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119708 : Forces 13 101 11 [1,0,6,0,4,9,7,0,8,10,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step65000 : Forces 13 101 10 [1,0,6,0,4,9,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119705⟩, True.intro⟩, step119706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119707⟩, True.intro⟩, step119708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119709 : Forces 13 101 11 [1,0,6,0,4,0,7,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step119710 : Forces 13 101 11 [1,10,6,0,4,0,7,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step119711 : Forces 13 101 11 [1,0,6,10,4,0,7,9,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step119712 : Forces 13 101 11 [1,0,6,0,4,10,7,9,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119713 : Forces 13 101 11 [1,0,6,0,4,0,7,9,8,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step65001 : Forces 13 101 10 [1,0,6,0,4,0,7,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step119709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119710⟩, True.intro⟩, step119711⟩, True.intro⟩, step119712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65002 : Forces 13 101 10 [1,0,6,0,4,0,7,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30682 : Forces 13 101 9 [1,0,6,0,4,0,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64998⟩, True.intro⟩, step64999⟩, True.intro⟩, step65000⟩, True.intro⟩, step65001⟩, True.intro⟩, step65002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65003 : Forces 13 101 10 [1,0,6,0,4,0,7,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step65004 : Forces 13 101 10 [1,9,6,0,4,0,7,0,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step65005 : Forces 13 101 10 [1,0,6,9,4,0,7,0,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step65006 : Forces 13 101 10 [1,0,6,0,4,9,7,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step190528 : Forces 13 101 12 [1,0,6,0,4,0,7,9,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step410941 : Forces 13 101 15 [1,11,6,0,4,0,7,9,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step410942 : Forces 13 101 15 [1,11,6,14,4,0,7,9,0,8,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step410943 : Forces 13 101 15 [1,11,6,0,4,14,7,9,0,8,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step410944 : Forces 13 101 15 [1,11,6,0,4,0,7,9,14,8,2,3] [] Required := by
  refine priced 10002 [(667,p 0x44831468a41852082902),(1333,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step362651 : Forces 13 101 14 [1,11,6,0,4,0,7,9,0,8,2,3] [] Required := by
  refine splitGap ?_ step410941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410942⟩, True.intro⟩, step410943⟩, True.intro⟩, True.intro⟩, step410944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278365 : Forces 13 101 13 [1,11,6,0,4,0,7,9,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step362651
  decide +kernel

theorem step190529 : Forces 13 101 12 [1,11,6,0,4,0,7,9,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step278365
  decide +kernel

theorem step190530 : Forces 13 101 12 [1,0,6,11,4,0,7,9,0,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step190531 : Forces 13 101 12 [1,0,6,0,4,11,7,9,0,8,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step190532 : Forces 13 101 12 [1,0,6,0,4,0,7,9,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step119714 : Forces 13 101 11 [1,0,6,0,4,0,7,9,0,8,2,3] [] Required := by
  refine splitGap ?_ step190528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190529⟩, True.intro⟩, step190530⟩, True.intro⟩, step190531⟩, True.intro⟩, True.intro⟩, step190532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65007 : Forces 13 101 10 [1,0,6,0,4,0,7,9,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step119714
  decide +kernel

theorem step65008 : Forces 13 101 10 [1,0,6,0,4,0,7,0,9,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30683 : Forces 13 101 9 [1,0,6,0,4,0,7,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step65003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65004⟩, True.intro⟩, step65005⟩, True.intro⟩, step65006⟩, True.intro⟩, step65007⟩, step65008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14051 : Forces 13 101 8 [1,0,6,0,4,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30678⟩, True.intro⟩, step30679⟩, True.intro⟩, step30680⟩, True.intro⟩, step30681⟩, step30682⟩, step30683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30684 : Forces 13 101 9 [1,0,6,0,4,0,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step119715 : Forces 13 101 11 [1,8,6,0,4,0,0,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step119716 : Forces 13 101 11 [1,8,6,10,4,0,0,7,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step119717 : Forces 13 101 11 [1,8,6,0,4,10,0,7,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step190533 : Forces 13 101 12 [1,8,6,0,4,0,10,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190534 : Forces 13 101 12 [1,8,6,11,4,0,10,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step190535 : Forces 13 101 12 [1,8,6,0,4,11,10,7,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step278366 : Forces 13 101 13 [1,8,6,0,4,0,10,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278367 : Forces 13 101 13 [1,8,6,12,4,0,10,7,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step362652 : Forces 13 101 14 [1,8,6,0,4,12,10,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362653 : Forces 13 101 14 [1,8,6,13,4,12,10,7,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step362654 : Forces 13 101 14 [1,8,6,0,4,12,10,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278368 : Forces 13 101 13 [1,8,6,0,4,12,10,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step362652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278369 : Forces 13 101 13 [1,8,6,0,4,0,10,7,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190536 : Forces 13 101 12 [1,8,6,0,4,0,10,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step278366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278367⟩, True.intro⟩, step278368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190537 : Forces 13 101 12 [1,8,6,0,4,0,10,7,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step119718 : Forces 13 101 11 [1,8,6,0,4,0,10,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step190533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190534⟩, True.intro⟩, step190535⟩, True.intro⟩, True.intro⟩, step190536⟩, step190537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190538 : Forces 13 101 12 [1,8,6,0,4,0,0,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190539 : Forces 13 101 12 [1,8,6,11,4,0,0,7,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step190540 : Forces 13 101 12 [1,8,6,0,4,11,0,7,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step278370 : Forces 13 101 13 [1,8,6,0,4,0,11,7,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278371 : Forces 13 101 13 [1,8,6,12,4,0,11,7,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step362655 : Forces 13 101 14 [1,8,6,0,4,12,11,7,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362656 : Forces 13 101 14 [1,8,6,13,4,12,11,7,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step362657 : Forces 13 101 14 [1,8,6,0,4,12,11,7,10,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278372 : Forces 13 101 13 [1,8,6,0,4,12,11,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step362655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278373 : Forces 13 101 13 [1,8,6,0,4,0,11,7,10,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190541 : Forces 13 101 12 [1,8,6,0,4,0,11,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step278370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278371⟩, True.intro⟩, step278372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190542 : Forces 13 101 12 [1,8,6,0,4,0,0,7,10,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] ?_
  decide +kernel

theorem step119719 : Forces 13 101 11 [1,8,6,0,4,0,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step190538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190539⟩, True.intro⟩, step190540⟩, step190541⟩, True.intro⟩, True.intro⟩, step190542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119720 : Forces 13 101 11 [1,8,6,0,4,0,0,7,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65009 : Forces 13 101 10 [1,8,6,0,4,0,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119716⟩, True.intro⟩, step119717⟩, step119718⟩, True.intro⟩, step119719⟩, step119720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30685 : Forces 13 101 9 [1,8,6,0,4,0,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65009
  decide +kernel

theorem step30686 : Forces 13 101 9 [1,0,6,8,4,0,0,7,0,0,2,3] [] Required := by
  refine priced 9999 [(392,p 0x32c9894194c8314418820c31a3082),(294,p 0x32c989413447314318818c3162882),(294,p 0xcae4a504cf18c5122082),(393,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step65010 : Forces 13 101 10 [1,0,6,0,4,8,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step190543 : Forces 13 101 12 [1,9,6,0,4,8,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190544 : Forces 13 101 12 [1,9,6,11,4,8,0,7,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step362658 : Forces 13 101 14 [1,9,6,0,4,8,11,7,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362659 : Forces 13 101 14 [1,9,6,13,4,8,11,7,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step410945 : Forces 13 101 15 [1,9,6,0,4,8,11,7,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410946 : Forces 13 101 15 [1,9,6,14,4,8,11,7,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step410947 : Forces 13 101 15 [1,9,6,0,4,8,11,7,13,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362660 : Forces 13 101 14 [1,9,6,0,4,8,11,7,13,0,2,3] [] Required := by
  refine splitGap ?_ step410945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362661 : Forces 13 101 14 [1,9,6,0,4,8,11,7,0,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278374 : Forces 13 101 13 [1,9,6,0,4,8,11,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step362658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362660⟩, step362661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190545 : Forces 13 101 12 [1,9,6,0,4,8,11,7,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278374
  decide +kernel

theorem step362662 : Forces 13 101 14 [1,9,6,0,4,8,0,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362663 : Forces 13 101 14 [1,9,6,13,4,8,0,7,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step410948 : Forces 13 101 15 [1,9,6,0,4,8,13,7,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410949 : Forces 13 101 15 [1,9,6,14,4,8,13,7,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step410950 : Forces 13 101 15 [1,9,6,0,4,8,13,7,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362664 : Forces 13 101 14 [1,9,6,0,4,8,13,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step410948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362665 : Forces 13 101 14 [1,9,6,0,4,8,0,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278375 : Forces 13 101 13 [1,9,6,0,4,8,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step362662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362663⟩, True.intro⟩, True.intro⟩, step362664⟩, True.intro⟩, True.intro⟩, step362665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190546 : Forces 13 101 12 [1,9,6,0,4,8,0,7,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278375
  decide +kernel

theorem step190547 : Forces 13 101 12 [1,9,6,0,4,8,0,7,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119721 : Forces 13 101 11 [1,9,6,0,4,8,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step190543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190544⟩, True.intro⟩, True.intro⟩, step190545⟩, True.intro⟩, step190546⟩, step190547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65011 : Forces 13 101 10 [1,9,6,0,4,8,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119721
  decide +kernel

theorem step65012 : Forces 13 101 10 [1,0,6,9,4,8,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step119722 : Forces 13 101 11 [1,0,6,0,4,8,9,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step119723 : Forces 13 101 11 [1,10,6,0,4,8,9,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step119724 : Forces 13 101 11 [1,0,6,10,4,8,9,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step119725 : Forces 13 101 11 [1,0,6,0,4,8,9,7,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119726 : Forces 13 101 11 [1,0,6,0,4,8,9,7,0,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65013 : Forces 13 101 10 [1,0,6,0,4,8,9,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119723⟩, True.intro⟩, step119724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119725⟩, step119726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119727 : Forces 13 101 11 [1,0,6,0,4,8,0,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step119728 : Forces 13 101 11 [1,10,6,0,4,8,0,7,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step119729 : Forces 13 101 11 [1,0,6,10,4,8,0,7,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step119730 : Forces 13 101 11 [1,0,6,0,4,8,10,7,9,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119731 : Forces 13 101 11 [1,0,6,0,4,8,0,7,9,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65014 : Forces 13 101 10 [1,0,6,0,4,8,0,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step119727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119728⟩, True.intro⟩, step119729⟩, True.intro⟩, True.intro⟩, step119730⟩, True.intro⟩, True.intro⟩, step119731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119732 : Forces 13 101 11 [1,0,6,0,4,8,0,7,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step119733 : Forces 13 101 11 [1,10,6,0,4,8,0,7,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119734 : Forces 13 101 11 [1,0,6,10,4,8,0,7,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119735 : Forces 13 101 11 [1,0,6,0,4,8,10,7,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step119736 : Forces 13 101 11 [1,0,6,0,4,8,0,7,10,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x10738910830e1882),(1,p 0x39ce)] ?_
  decide +kernel

theorem step65015 : Forces 13 101 10 [1,0,6,0,4,8,0,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step119732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119733⟩, True.intro⟩, step119734⟩, True.intro⟩, True.intro⟩, step119735⟩, True.intro⟩, step119736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30687 : Forces 13 101 9 [1,0,6,0,4,8,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65011⟩, True.intro⟩, step65012⟩, True.intro⟩, True.intro⟩, step65013⟩, True.intro⟩, step65014⟩, step65015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65016 : Forces 13 101 10 [1,0,6,0,4,0,8,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step65017 : Forces 13 101 10 [1,9,6,0,4,0,8,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step65018 : Forces 13 101 10 [1,0,6,9,4,0,8,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step119737 : Forces 13 101 11 [1,0,6,0,4,9,8,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step119738 : Forces 13 101 11 [1,10,6,0,4,9,8,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step119739 : Forces 13 101 11 [1,0,6,10,4,9,8,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step119740 : Forces 13 101 11 [1,0,6,0,4,9,8,7,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119741 : Forces 13 101 11 [1,0,6,0,4,9,8,7,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step65019 : Forces 13 101 10 [1,0,6,0,4,9,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119738⟩, True.intro⟩, step119739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119740⟩, step119741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65020 : Forces 13 101 10 [1,0,6,0,4,0,8,7,9,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step119742 : Forces 13 101 11 [1,0,6,0,4,0,8,7,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step119743 : Forces 13 101 11 [1,10,6,0,4,0,8,7,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step119744 : Forces 13 101 11 [1,0,6,10,4,0,8,7,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119745 : Forces 13 101 11 [1,0,6,0,4,10,8,7,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step119746 : Forces 13 101 11 [1,0,6,0,4,0,8,7,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step65021 : Forces 13 101 10 [1,0,6,0,4,0,8,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step119742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119743⟩, True.intro⟩, step119744⟩, True.intro⟩, step119745⟩, True.intro⟩, True.intro⟩, step119746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30688 : Forces 13 101 9 [1,0,6,0,4,0,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65017⟩, True.intro⟩, step65018⟩, True.intro⟩, step65019⟩, True.intro⟩, True.intro⟩, step65020⟩, step65021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65022 : Forces 13 101 10 [1,0,6,0,4,0,0,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step65023 : Forces 13 101 10 [1,9,6,0,4,0,0,7,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step65024 : Forces 13 101 10 [1,0,6,9,4,0,0,7,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step119747 : Forces 13 101 11 [1,0,6,0,4,9,0,7,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step278376 : Forces 13 101 13 [1,10,6,0,4,9,0,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278377 : Forces 13 101 13 [1,10,6,12,4,9,0,7,8,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step410951 : Forces 13 101 15 [1,10,6,0,4,9,12,7,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410952 : Forces 13 101 15 [1,10,6,14,4,9,12,7,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step410953 : Forces 13 101 15 [1,10,6,0,4,9,12,7,8,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362666 : Forces 13 101 14 [1,10,6,0,4,9,12,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step410951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278378 : Forces 13 101 13 [1,10,6,0,4,9,12,7,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step362666
  decide +kernel

theorem step278379 : Forces 13 101 13 [1,10,6,0,4,9,0,7,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step190548 : Forces 13 101 12 [1,10,6,0,4,9,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step278376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278377⟩, True.intro⟩, True.intro⟩, step278378⟩, True.intro⟩, True.intro⟩, step278379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119748 : Forces 13 101 11 [1,10,6,0,4,9,0,7,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step190548
  decide +kernel

theorem step119749 : Forces 13 101 11 [1,0,6,10,4,9,0,7,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step119750 : Forces 13 101 11 [1,0,6,0,4,9,10,7,8,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119751 : Forces 13 101 11 [1,0,6,0,4,9,0,7,8,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65025 : Forces 13 101 10 [1,0,6,0,4,9,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step119747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119748⟩, True.intro⟩, step119749⟩, True.intro⟩, True.intro⟩, step119750⟩, True.intro⟩, True.intro⟩, step119751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65026 : Forces 13 101 10 [1,0,6,0,4,0,9,7,8,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65027 : Forces 13 101 10 [1,0,6,0,4,0,0,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30689 : Forces 13 101 9 [1,0,6,0,4,0,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step65022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65023⟩, True.intro⟩, step65024⟩, True.intro⟩, step65025⟩, step65026⟩, True.intro⟩, True.intro⟩, step65027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65028 : Forces 13 101 10 [1,0,6,0,4,0,0,7,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step65029 : Forces 13 101 10 [1,9,6,0,4,0,0,7,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step65030 : Forces 13 101 10 [1,0,6,9,4,0,0,7,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step65031 : Forces 13 101 10 [1,0,6,0,4,9,0,7,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step190549 : Forces 13 101 12 [1,0,6,0,4,0,9,7,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step410954 : Forces 13 101 15 [1,11,6,0,4,0,9,7,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step410955 : Forces 13 101 15 [1,11,6,14,4,0,9,7,0,8,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step410956 : Forces 13 101 15 [1,11,6,0,4,14,9,7,0,8,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step410957 : Forces 13 101 15 [1,11,6,0,4,0,9,7,14,8,2,3] [] Required := by
  refine priced 10002 [(667,p 0x44831468a41852082902),(1333,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step362667 : Forces 13 101 14 [1,11,6,0,4,0,9,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step410954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410955⟩, True.intro⟩, step410956⟩, True.intro⟩, True.intro⟩, step410957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278380 : Forces 13 101 13 [1,11,6,0,4,0,9,7,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step362667
  decide +kernel

theorem step190550 : Forces 13 101 12 [1,11,6,0,4,0,9,7,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step278380
  decide +kernel

theorem step190551 : Forces 13 101 12 [1,0,6,11,4,0,9,7,0,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step278381 : Forces 13 101 13 [1,0,6,0,4,11,9,7,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step278382 : Forces 13 101 13 [1,12,6,0,4,11,9,7,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step278383 : Forces 13 101 13 [1,0,6,12,4,11,9,7,0,8,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step278384 : Forces 13 101 13 [1,0,6,0,4,11,9,7,12,8,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step190552 : Forces 13 101 12 [1,0,6,0,4,11,9,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step278381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step278382⟩, True.intro⟩, step278383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190553 : Forces 13 101 12 [1,0,6,0,4,0,9,7,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step119752 : Forces 13 101 11 [1,0,6,0,4,0,9,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step190549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190550⟩, True.intro⟩, step190551⟩, True.intro⟩, step190552⟩, True.intro⟩, True.intro⟩, step190553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65032 : Forces 13 101 10 [1,0,6,0,4,0,9,7,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step119752
  decide +kernel

theorem step65033 : Forces 13 101 10 [1,0,6,0,4,0,0,7,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30690 : Forces 13 101 9 [1,0,6,0,4,0,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step65028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65029⟩, True.intro⟩, step65030⟩, True.intro⟩, step65031⟩, step65032⟩, True.intro⟩, step65033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14052 : Forces 13 101 8 [1,0,6,0,4,0,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30685⟩, True.intro⟩, step30686⟩, True.intro⟩, step30687⟩, step30688⟩, True.intro⟩, step30689⟩, step30690⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
