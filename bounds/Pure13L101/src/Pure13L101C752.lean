import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31451 : Forces 13 101 9 [1,0,7,0,0,6,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step122004 : Forces 13 101 11 [1,8,7,0,0,6,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step194781 : Forces 13 101 12 [1,8,7,10,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194782 : Forces 13 101 12 [1,8,7,10,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step194783 : Forces 13 101 12 [1,8,7,10,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194784 : Forces 13 101 12 [1,8,7,10,0,6,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194785 : Forces 13 101 12 [1,8,7,10,0,6,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122005 : Forces 13 101 11 [1,8,7,10,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194782⟩, True.intro⟩, step194783⟩, True.intro⟩, step194784⟩, step194785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122006 : Forces 13 101 11 [1,8,7,0,10,6,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step122007 : Forces 13 101 11 [1,8,7,0,0,6,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step194786 : Forces 13 101 12 [1,8,7,0,0,6,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step283591 : Forces 13 101 13 [1,8,7,11,0,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283592 : Forces 13 101 13 [1,8,7,11,12,6,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step283593 : Forces 13 101 13 [1,8,7,11,0,6,12,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step283594 : Forces 13 101 13 [1,8,7,11,0,6,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194787 : Forces 13 101 12 [1,8,7,11,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283592⟩, True.intro⟩, step283593⟩, True.intro⟩, True.intro⟩, step283594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283595 : Forces 13 101 13 [1,8,7,0,11,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step365919 : Forces 13 101 14 [1,8,7,12,11,6,0,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365920 : Forces 13 101 14 [1,8,7,12,11,6,13,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step365921 : Forces 13 101 14 [1,8,7,12,11,6,0,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step283596 : Forces 13 101 13 [1,8,7,12,11,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365920⟩, True.intro⟩, True.intro⟩, step365921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283597 : Forces 13 101 13 [1,8,7,0,11,6,12,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step283598 : Forces 13 101 13 [1,8,7,0,11,6,0,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194788 : Forces 13 101 12 [1,8,7,0,11,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283596⟩, True.intro⟩, True.intro⟩, step283597⟩, True.intro⟩, True.intro⟩, step283598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194789 : Forces 13 101 12 [1,8,7,0,0,6,11,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194790 : Forces 13 101 12 [1,8,7,0,0,6,0,4,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122008 : Forces 13 101 11 [1,8,7,0,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194787⟩, step194788⟩, True.intro⟩, step194789⟩, True.intro⟩, True.intro⟩, step194790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122009 : Forces 13 101 11 [1,8,7,0,0,6,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66602 : Forces 13 101 10 [1,8,7,0,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step122004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122005⟩, step122006⟩, True.intro⟩, step122007⟩, True.intro⟩, step122008⟩, step122009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31452 : Forces 13 101 9 [1,8,7,0,0,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66602
  decide +kernel

theorem step66603 : Forces 13 101 10 [1,0,7,8,0,6,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194791 : Forces 13 101 12 [1,9,7,8,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194792 : Forces 13 101 12 [1,9,7,8,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step194793 : Forces 13 101 12 [1,9,7,8,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step194794 : Forces 13 101 12 [1,9,7,8,0,6,0,4,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step194795 : Forces 13 101 12 [1,9,7,8,0,6,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122010 : Forces 13 101 11 [1,9,7,8,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194792⟩, True.intro⟩, step194793⟩, True.intro⟩, step194794⟩, step194795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66604 : Forces 13 101 10 [1,9,7,8,0,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122010
  decide +kernel

theorem step66605 : Forces 13 101 10 [1,0,7,8,9,6,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step66606 : Forces 13 101 10 [1,0,7,8,0,6,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step122011 : Forces 13 101 11 [1,0,7,8,0,6,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step283599 : Forces 13 101 13 [1,10,7,8,0,6,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283600 : Forces 13 101 13 [1,10,7,8,12,6,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283601 : Forces 13 101 13 [1,10,7,8,0,6,12,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step283602 : Forces 13 101 13 [1,10,7,8,0,6,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194796 : Forces 13 101 12 [1,10,7,8,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283600⟩, True.intro⟩, step283601⟩, True.intro⟩, True.intro⟩, step283602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122012 : Forces 13 101 11 [1,10,7,8,0,6,0,4,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step194796
  decide +kernel

theorem step122013 : Forces 13 101 11 [1,0,7,8,10,6,0,4,9,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step122014 : Forces 13 101 11 [1,0,7,8,0,6,10,4,9,0,2,3] [] Required := by
  refine priced 10000 [(57,p 0x64c524629031472641481ca31a3082),(1035,p 0x326292314822314818a3122082),(805,p 0x14a50e1882)] ?_
  decide +kernel

theorem step122015 : Forces 13 101 11 [1,0,7,8,0,6,0,4,9,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step66607 : Forces 13 101 10 [1,0,7,8,0,6,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step122011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122012⟩, True.intro⟩, True.intro⟩, step122013⟩, True.intro⟩, step122014⟩, True.intro⟩, True.intro⟩, step122015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122016 : Forces 13 101 11 [1,0,7,8,0,6,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step122017 : Forces 13 101 11 [1,10,7,8,0,6,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step122018 : Forces 13 101 11 [1,0,7,8,10,6,0,4,0,9,2,3] [] Required := by
  refine priced 10000 [(556,p 0x3262504c839841ca20e4162882),(555,p 0x3262504c839841ca1ce4122082),(556,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step122019 : Forces 13 101 11 [1,0,7,8,0,6,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step122020 : Forces 13 101 11 [1,0,7,8,0,6,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66608 : Forces 13 101 10 [1,0,7,8,0,6,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step122016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122017⟩, True.intro⟩, True.intro⟩, step122018⟩, True.intro⟩, step122019⟩, True.intro⟩, step122020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31453 : Forces 13 101 9 [1,0,7,8,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66604⟩, True.intro⟩, True.intro⟩, step66605⟩, True.intro⟩, step66606⟩, True.intro⟩, step66607⟩, step66608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66609 : Forces 13 101 10 [1,0,7,0,8,6,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step194797 : Forces 13 101 12 [1,9,7,0,8,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194798 : Forces 13 101 12 [1,9,7,11,8,6,0,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step194799 : Forces 13 101 12 [1,9,7,0,8,6,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step283603 : Forces 13 101 13 [1,9,7,0,8,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283604 : Forces 13 101 13 [1,9,7,12,8,6,0,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283605 : Forces 13 101 13 [1,9,7,0,8,6,12,4,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step283606 : Forces 13 101 13 [1,9,7,0,8,6,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194800 : Forces 13 101 12 [1,9,7,0,8,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283604⟩, True.intro⟩, True.intro⟩, step283605⟩, True.intro⟩, True.intro⟩, step283606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194801 : Forces 13 101 12 [1,9,7,0,8,6,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122021 : Forces 13 101 11 [1,9,7,0,8,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194798⟩, True.intro⟩, True.intro⟩, step194799⟩, True.intro⟩, step194800⟩, step194801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66610 : Forces 13 101 10 [1,9,7,0,8,6,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122021
  decide +kernel

theorem step66611 : Forces 13 101 10 [1,0,7,9,8,6,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step66612 : Forces 13 101 10 [1,0,7,0,8,6,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66613 : Forces 13 101 10 [1,0,7,0,8,6,0,4,9,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66614 : Forces 13 101 10 [1,0,7,0,8,6,0,4,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31454 : Forces 13 101 9 [1,0,7,0,8,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66610⟩, True.intro⟩, step66611⟩, True.intro⟩, True.intro⟩, step66612⟩, True.intro⟩, step66613⟩, step66614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31455 : Forces 13 101 9 [1,0,7,0,0,6,8,4,0,0,2,3] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(333,p 0xca64a502c910830e1882)] ?_
  decide +kernel

theorem step66615 : Forces 13 101 10 [1,0,7,0,0,6,0,4,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step194802 : Forces 13 101 12 [1,9,7,0,0,6,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step365922 : Forces 13 101 14 [1,9,7,11,0,6,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365923 : Forces 13 101 14 [1,9,7,11,13,6,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step365924 : Forces 13 101 14 [1,9,7,11,0,6,13,4,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365925 : Forces 13 101 14 [1,9,7,11,0,6,0,4,8,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step283607 : Forces 13 101 13 [1,9,7,11,0,6,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365923⟩, True.intro⟩, step365924⟩, True.intro⟩, True.intro⟩, step365925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194803 : Forces 13 101 12 [1,9,7,11,0,6,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step283607
  decide +kernel

theorem step194804 : Forces 13 101 12 [1,9,7,0,11,6,0,4,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step194805 : Forces 13 101 12 [1,9,7,0,0,6,11,4,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step194806 : Forces 13 101 12 [1,9,7,0,0,6,0,4,8,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122022 : Forces 13 101 11 [1,9,7,0,0,6,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194803⟩, step194804⟩, True.intro⟩, step194805⟩, True.intro⟩, True.intro⟩, step194806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66616 : Forces 13 101 10 [1,9,7,0,0,6,0,4,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122022
  decide +kernel

theorem step66617 : Forces 13 101 10 [1,0,7,9,0,6,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314918a41324e622314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66618 : Forces 13 101 10 [1,0,7,0,9,6,0,4,8,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66619 : Forces 13 101 10 [1,0,7,0,0,6,9,4,8,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step66620 : Forces 13 101 10 [1,0,7,0,0,6,0,4,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step31456 : Forces 13 101 9 [1,0,7,0,0,6,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step66615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66616⟩, True.intro⟩, step66617⟩, step66618⟩, True.intro⟩, step66619⟩, True.intro⟩, True.intro⟩, step66620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66621 : Forces 13 101 10 [1,0,7,0,0,6,0,4,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step66622 : Forces 13 101 10 [1,9,7,0,0,6,0,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step194807 : Forces 13 101 12 [1,0,7,9,0,6,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step412660 : Forces 13 101 15 [1,11,7,9,0,6,0,4,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step436056 : Forces 13 101 16 [1,11,7,9,14,6,0,4,0,8,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step436057 : Forces 13 101 16 [1,11,7,9,14,6,15,4,0,8,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step436058 : Forces 13 101 16 [1,11,7,9,14,6,0,4,15,8,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step412661 : Forces 13 101 15 [1,11,7,9,14,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step436056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436057⟩, True.intro⟩, step436058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412662 : Forces 13 101 15 [1,11,7,9,0,6,14,4,0,8,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step412663 : Forces 13 101 15 [1,11,7,9,0,6,0,4,14,8,2,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step365926 : Forces 13 101 14 [1,11,7,9,0,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step412660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412661⟩, True.intro⟩, step412662⟩, True.intro⟩, step412663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283608 : Forces 13 101 13 [1,11,7,9,0,6,0,4,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step365926
  decide +kernel

theorem step194808 : Forces 13 101 12 [1,11,7,9,0,6,0,4,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step283608
  decide +kernel

theorem step194809 : Forces 13 101 12 [1,0,7,9,11,6,0,4,0,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc20e5122082),(1,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step194810 : Forces 13 101 12 [1,0,7,9,0,6,11,4,0,8,2,3] [] Required := by
  refine priced 9998 [(833,p 0x326250252722314818a3122082),(834,p 0x992940d14a40e1882),(416,p 0x264a5018a50e1882)] ?_
  decide +kernel

theorem step194811 : Forces 13 101 12 [1,0,7,9,0,6,0,4,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step122023 : Forces 13 101 11 [1,0,7,9,0,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194808⟩, True.intro⟩, True.intro⟩, step194809⟩, True.intro⟩, step194810⟩, True.intro⟩, step194811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66623 : Forces 13 101 10 [1,0,7,9,0,6,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step122023
  decide +kernel

theorem step194812 : Forces 13 101 12 [1,0,7,0,9,6,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step412664 : Forces 13 101 15 [1,11,7,0,9,6,0,4,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445796 : Forces 13 101 17 [1,11,7,14,9,6,0,4,0,8,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step449592 : Forces 13 101 18 [1,11,7,14,9,6,16,4,0,8,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449593 : Forces 13 101 18 [1,11,7,14,9,6,16,4,17,8,2,3] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step445797 : Forces 13 101 17 [1,11,7,14,9,6,16,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step449592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445798 : Forces 13 101 17 [1,11,7,14,9,6,0,4,16,8,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step436059 : Forces 13 101 16 [1,11,7,14,9,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step445796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445797⟩, True.intro⟩, step445798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412665 : Forces 13 101 15 [1,11,7,14,9,6,0,4,0,8,2,3] [] Required := by
  refine advance 4 6 ?_ step436059
  decide +kernel

theorem step412666 : Forces 13 101 15 [1,11,7,0,9,6,14,4,0,8,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step412667 : Forces 13 101 15 [1,11,7,0,9,6,0,4,14,8,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step365927 : Forces 13 101 14 [1,11,7,0,9,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step412664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412665⟩, True.intro⟩, True.intro⟩, step412666⟩, True.intro⟩, step412667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283609 : Forces 13 101 13 [1,11,7,0,9,6,0,4,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step365927
  decide +kernel

theorem step194813 : Forces 13 101 12 [1,11,7,0,9,6,0,4,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step283609
  decide +kernel

theorem step194814 : Forces 13 101 12 [1,0,7,11,9,6,0,4,0,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc20e5122082),(1,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step194815 : Forces 13 101 12 [1,0,7,0,9,6,11,4,0,8,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194816 : Forces 13 101 12 [1,0,7,0,9,6,0,4,11,8,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step122024 : Forces 13 101 11 [1,0,7,0,9,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194813⟩, True.intro⟩, step194814⟩, True.intro⟩, True.intro⟩, step194815⟩, True.intro⟩, step194816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66624 : Forces 13 101 10 [1,0,7,0,9,6,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step122024
  decide +kernel

theorem step66625 : Forces 13 101 10 [1,0,7,0,0,6,9,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step66626 : Forces 13 101 10 [1,0,7,0,0,6,0,4,9,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step31457 : Forces 13 101 9 [1,0,7,0,0,6,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step66621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66622⟩, True.intro⟩, step66623⟩, step66624⟩, True.intro⟩, step66625⟩, True.intro⟩, step66626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14244 : Forces 13 101 8 [1,0,7,0,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31452⟩, True.intro⟩, step31453⟩, step31454⟩, True.intro⟩, step31455⟩, True.intro⟩, step31456⟩, step31457⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
