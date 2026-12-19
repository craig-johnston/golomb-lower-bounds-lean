import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43175 : Forces 13 101 9 [1,0,7,0,0,6,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step152683 : Forces 13 101 11 [1,8,7,0,0,6,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step233449 : Forces 13 101 12 [1,8,7,10,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233450 : Forces 13 101 12 [1,8,7,10,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step233451 : Forces 13 101 12 [1,8,7,10,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step233452 : Forces 13 101 12 [1,8,7,10,0,6,0,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233453 : Forces 13 101 12 [1,8,7,10,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152684 : Forces 13 101 11 [1,8,7,10,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233450⟩, True.intro⟩, step233451⟩, True.intro⟩, step233452⟩, step233453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152685 : Forces 13 101 11 [1,8,7,0,10,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step152686 : Forces 13 101 11 [1,8,7,0,0,6,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step233454 : Forces 13 101 12 [1,8,7,0,0,6,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step328448 : Forces 13 101 13 [1,8,7,11,0,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328449 : Forces 13 101 13 [1,8,7,11,12,6,0,4,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step328450 : Forces 13 101 13 [1,8,7,11,0,6,12,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step328451 : Forces 13 101 13 [1,8,7,11,0,6,0,4,10,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233455 : Forces 13 101 12 [1,8,7,11,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328449⟩, True.intro⟩, step328450⟩, True.intro⟩, True.intro⟩, step328451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328452 : Forces 13 101 13 [1,8,7,0,11,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394073 : Forces 13 101 14 [1,8,7,12,11,6,0,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394074 : Forces 13 101 14 [1,8,7,12,11,6,13,4,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394075 : Forces 13 101 14 [1,8,7,12,11,6,0,4,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step328453 : Forces 13 101 13 [1,8,7,12,11,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step394073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394074⟩, True.intro⟩, True.intro⟩, step394075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328454 : Forces 13 101 13 [1,8,7,0,11,6,12,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step328455 : Forces 13 101 13 [1,8,7,0,11,6,0,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233456 : Forces 13 101 12 [1,8,7,0,11,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328453⟩, True.intro⟩, True.intro⟩, step328454⟩, True.intro⟩, True.intro⟩, step328455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233457 : Forces 13 101 12 [1,8,7,0,0,6,11,4,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step233458 : Forces 13 101 12 [1,8,7,0,0,6,0,4,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152687 : Forces 13 101 11 [1,8,7,0,0,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233455⟩, step233456⟩, True.intro⟩, step233457⟩, True.intro⟩, True.intro⟩, step233458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152688 : Forces 13 101 11 [1,8,7,0,0,6,0,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89759 : Forces 13 101 10 [1,8,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152684⟩, step152685⟩, True.intro⟩, step152686⟩, True.intro⟩, step152687⟩, step152688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43176 : Forces 13 101 9 [1,8,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89759
  decide +kernel

theorem step89760 : Forces 13 101 10 [1,0,7,8,0,6,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step233459 : Forces 13 101 12 [1,9,7,8,0,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step233460 : Forces 13 101 12 [1,9,7,8,11,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step233461 : Forces 13 101 12 [1,9,7,8,0,6,11,4,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step233462 : Forces 13 101 12 [1,9,7,8,0,6,0,4,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step233463 : Forces 13 101 12 [1,9,7,8,0,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152689 : Forces 13 101 11 [1,9,7,8,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233460⟩, True.intro⟩, step233461⟩, True.intro⟩, step233462⟩, step233463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89761 : Forces 13 101 10 [1,9,7,8,0,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152689
  decide +kernel

theorem step89762 : Forces 13 101 10 [1,0,7,8,9,6,0,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step89763 : Forces 13 101 10 [1,0,7,8,0,6,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step152690 : Forces 13 101 11 [1,0,7,8,0,6,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step328456 : Forces 13 101 13 [1,10,7,8,0,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step328457 : Forces 13 101 13 [1,10,7,8,12,6,0,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328458 : Forces 13 101 13 [1,10,7,8,0,6,12,4,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step328459 : Forces 13 101 13 [1,10,7,8,0,6,0,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233464 : Forces 13 101 12 [1,10,7,8,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328457⟩, True.intro⟩, step328458⟩, True.intro⟩, True.intro⟩, step328459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152691 : Forces 13 101 11 [1,10,7,8,0,6,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233464
  decide +kernel

theorem step152692 : Forces 13 101 11 [1,0,7,8,10,6,0,4,9,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step233465 : Forces 13 101 12 [1,0,7,8,0,6,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step450424 : Forces 13 101 18 [1,11,7,8,0,6,10,4,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step450425 : Forces 13 101 18 [1,11,7,8,17,6,10,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step450426 : Forces 13 101 18 [1,11,7,8,0,6,10,4,9,17,3,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step448852 : Forces 13 101 17 [1,11,7,8,0,6,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step450424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442956 : Forces 13 101 16 [1,11,7,8,0,6,10,4,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step448852
  decide +kernel

theorem step428209 : Forces 13 101 15 [1,11,7,8,0,6,10,4,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step442956
  decide +kernel

theorem step394076 : Forces 13 101 14 [1,11,7,8,0,6,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step428209
  decide +kernel

theorem step328460 : Forces 13 101 13 [1,11,7,8,0,6,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394076
  decide +kernel

theorem step233466 : Forces 13 101 12 [1,11,7,8,0,6,10,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step328460
  decide +kernel

theorem step233467 : Forces 13 101 12 [1,0,7,8,11,6,10,4,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step233468 : Forces 13 101 12 [1,0,7,8,0,6,10,4,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step152693 : Forces 13 101 11 [1,0,7,8,0,6,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step233466⟩, True.intro⟩, True.intro⟩, step233467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152694 : Forces 13 101 11 [1,0,7,8,0,6,0,4,9,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step89764 : Forces 13 101 10 [1,0,7,8,0,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152691⟩, True.intro⟩, True.intro⟩, step152692⟩, True.intro⟩, step152693⟩, True.intro⟩, True.intro⟩, step152694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152695 : Forces 13 101 11 [1,0,7,8,0,6,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step394077 : Forces 13 101 14 [1,10,7,8,0,6,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step394078 : Forces 13 101 14 [1,10,7,8,13,6,0,4,0,9,3,2] [] Required := by
  refine priced 16 [(1,p 0x192d282241cc),(3,p 0x1525282241cc)] ?_
  decide +kernel

theorem step394079 : Forces 13 101 14 [1,10,7,8,0,6,13,4,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step394080 : Forces 13 101 14 [1,10,7,8,0,6,0,4,13,9,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step328461 : Forces 13 101 13 [1,10,7,8,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step394077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394078⟩, True.intro⟩, step394079⟩, True.intro⟩, step394080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233469 : Forces 13 101 12 [1,10,7,8,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328461
  decide +kernel

theorem step152696 : Forces 13 101 11 [1,10,7,8,0,6,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step233469
  decide +kernel

theorem step152697 : Forces 13 101 11 [1,0,7,8,10,6,0,4,0,9,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step152698 : Forces 13 101 11 [1,0,7,8,0,6,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152699 : Forces 13 101 11 [1,0,7,8,0,6,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89765 : Forces 13 101 10 [1,0,7,8,0,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152696⟩, True.intro⟩, True.intro⟩, step152697⟩, True.intro⟩, step152698⟩, True.intro⟩, step152699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43177 : Forces 13 101 9 [1,0,7,8,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89761⟩, True.intro⟩, True.intro⟩, step89762⟩, True.intro⟩, step89763⟩, True.intro⟩, step89764⟩, step89765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89766 : Forces 13 101 10 [1,0,7,0,8,6,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step233470 : Forces 13 101 12 [1,9,7,0,8,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step233471 : Forces 13 101 12 [1,9,7,11,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0992730839439c8),(476,p 0x1964c4a0990730839439c8),(477,p 0x65325282241cc)] ?_
  decide +kernel

theorem step233472 : Forces 13 101 12 [1,9,7,0,8,6,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step328462 : Forces 13 101 13 [1,9,7,0,8,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328463 : Forces 13 101 13 [1,9,7,12,8,6,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328464 : Forces 13 101 13 [1,9,7,0,8,6,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step328465 : Forces 13 101 13 [1,9,7,0,8,6,0,4,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233473 : Forces 13 101 12 [1,9,7,0,8,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328463⟩, True.intro⟩, True.intro⟩, step328464⟩, True.intro⟩, True.intro⟩, step328465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233474 : Forces 13 101 12 [1,9,7,0,8,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152700 : Forces 13 101 11 [1,9,7,0,8,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233471⟩, True.intro⟩, True.intro⟩, step233472⟩, True.intro⟩, step233473⟩, step233474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89767 : Forces 13 101 10 [1,9,7,0,8,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152700
  decide +kernel

theorem step89768 : Forces 13 101 10 [1,0,7,9,8,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939841ca1ce4162882),(834,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step89769 : Forces 13 101 10 [1,0,7,0,8,6,9,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e25261292911c83162882),(833,p 0x653252812938b10830e1882),(417,p 0x32992940b10830e1882),(416,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step152701 : Forces 13 101 11 [1,0,7,0,8,6,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step328466 : Forces 13 101 13 [1,10,7,0,8,6,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328467 : Forces 13 101 13 [1,10,7,12,8,6,0,4,9,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328468 : Forces 13 101 13 [1,10,7,0,8,6,12,4,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step328469 : Forces 13 101 13 [1,10,7,0,8,6,0,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233475 : Forces 13 101 12 [1,10,7,0,8,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328467⟩, True.intro⟩, True.intro⟩, step328468⟩, True.intro⟩, True.intro⟩, step328469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152702 : Forces 13 101 11 [1,10,7,0,8,6,0,4,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233475
  decide +kernel

theorem step152703 : Forces 13 101 11 [1,0,7,10,8,6,0,4,9,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step152704 : Forces 13 101 11 [1,0,7,0,8,6,10,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step152705 : Forces 13 101 11 [1,0,7,0,8,6,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89770 : Forces 13 101 10 [1,0,7,0,8,6,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152702⟩, True.intro⟩, step152703⟩, True.intro⟩, True.intro⟩, step152704⟩, True.intro⟩, True.intro⟩, step152705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89771 : Forces 13 101 10 [1,0,7,0,8,6,0,4,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step43178 : Forces 13 101 9 [1,0,7,0,8,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89767⟩, True.intro⟩, step89768⟩, True.intro⟩, True.intro⟩, step89769⟩, True.intro⟩, step89770⟩, step89771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89772 : Forces 13 101 10 [1,0,7,0,0,6,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step89773 : Forces 13 101 10 [1,9,7,0,0,6,8,4,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step152706 : Forces 13 101 11 [1,0,7,9,0,6,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step152707 : Forces 13 101 11 [1,10,7,9,0,6,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step152708 : Forces 13 101 11 [1,0,7,9,10,6,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152709 : Forces 13 101 11 [1,0,7,9,0,6,8,4,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step152710 : Forces 13 101 11 [1,0,7,9,0,6,8,4,0,10,3,2] [] Required := by
  refine priced 10007 [(455,p 0x64c4a0624e312622414820a31a3082),(2727,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step89774 : Forces 13 101 10 [1,0,7,9,0,6,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152707⟩, True.intro⟩, True.intro⟩, step152708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152709⟩, step152710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89775 : Forces 13 101 10 [1,0,7,0,9,6,8,4,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0624e25261292911c83162882),(833,p 0x653252812938b10830e1882),(417,p 0x32992940b10830e1882),(416,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step89776 : Forces 13 101 10 [1,0,7,0,0,6,8,4,9,0,3,2] [] Required := by
  refine priced 10006 [(179,p 0x19314918a40c51c628c4d320831a3082),(714,p 0x64c524629044d1483122082),(893,p 0x529434910830e1882),(178,p 0x10840a1082)] ?_
  decide +kernel

theorem step89777 : Forces 13 101 10 [1,0,7,0,0,6,8,4,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step43179 : Forces 13 101 9 [1,0,7,0,0,6,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89773⟩, True.intro⟩, step89774⟩, step89775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89776⟩, step89777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89778 : Forces 13 101 10 [1,0,7,0,0,6,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step233476 : Forces 13 101 12 [1,9,7,0,0,6,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step394081 : Forces 13 101 14 [1,9,7,11,0,6,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428210 : Forces 13 101 15 [1,9,7,11,13,6,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428211 : Forces 13 101 15 [1,9,7,11,13,6,14,4,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step428212 : Forces 13 101 15 [1,9,7,11,13,6,0,4,8,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394082 : Forces 13 101 14 [1,9,7,11,13,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step428210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428211⟩, True.intro⟩, True.intro⟩, step428212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394083 : Forces 13 101 14 [1,9,7,11,0,6,13,4,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step394084 : Forces 13 101 14 [1,9,7,11,0,6,0,4,8,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step328470 : Forces 13 101 13 [1,9,7,11,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step394081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394082⟩, True.intro⟩, step394083⟩, True.intro⟩, True.intro⟩, step394084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233477 : Forces 13 101 12 [1,9,7,11,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328470
  decide +kernel

theorem step233478 : Forces 13 101 12 [1,9,7,0,11,6,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step233479 : Forces 13 101 12 [1,9,7,0,0,6,11,4,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step233480 : Forces 13 101 12 [1,9,7,0,0,6,0,4,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152711 : Forces 13 101 11 [1,9,7,0,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step233476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233477⟩, step233478⟩, True.intro⟩, step233479⟩, True.intro⟩, True.intro⟩, step233480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89779 : Forces 13 101 10 [1,9,7,0,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152711
  decide +kernel

theorem step152712 : Forces 13 101 11 [1,0,7,9,0,6,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step394085 : Forces 13 101 14 [1,10,7,9,0,6,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step394086 : Forces 13 101 14 [1,10,7,9,13,6,0,4,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step394087 : Forces 13 101 14 [1,10,7,9,0,6,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step394088 : Forces 13 101 14 [1,10,7,9,0,6,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step328471 : Forces 13 101 13 [1,10,7,9,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step394085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394086⟩, True.intro⟩, step394087⟩, True.intro⟩, True.intro⟩, step394088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233481 : Forces 13 101 12 [1,10,7,9,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328471
  decide +kernel

theorem step152713 : Forces 13 101 11 [1,10,7,9,0,6,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233481
  decide +kernel

theorem step152714 : Forces 13 101 11 [1,0,7,9,10,6,0,4,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152715 : Forces 13 101 11 [1,0,7,9,0,6,10,4,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step152716 : Forces 13 101 11 [1,0,7,9,0,6,0,4,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step89780 : Forces 13 101 10 [1,0,7,9,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152713⟩, True.intro⟩, True.intro⟩, step152714⟩, True.intro⟩, step152715⟩, True.intro⟩, True.intro⟩, step152716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152717 : Forces 13 101 11 [1,0,7,0,9,6,0,4,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step394089 : Forces 13 101 14 [1,10,7,0,9,6,0,4,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394090 : Forces 13 101 14 [1,10,7,13,9,6,0,4,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step394091 : Forces 13 101 14 [1,10,7,0,9,6,13,4,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step394092 : Forces 13 101 14 [1,10,7,0,9,6,0,4,8,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step328472 : Forces 13 101 13 [1,10,7,0,9,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step394089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394090⟩, True.intro⟩, True.intro⟩, step394091⟩, True.intro⟩, True.intro⟩, step394092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233482 : Forces 13 101 12 [1,10,7,0,9,6,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328472
  decide +kernel

theorem step152718 : Forces 13 101 11 [1,10,7,0,9,6,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step233482
  decide +kernel

theorem step152719 : Forces 13 101 11 [1,0,7,10,9,6,0,4,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step152720 : Forces 13 101 11 [1,0,7,0,9,6,10,4,8,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x326292314814a38f1883162882),(938,p 0x19314918a40d1883122082),(781,p 0x10840e1882)] ?_
  decide +kernel

theorem step152721 : Forces 13 101 11 [1,0,7,0,9,6,0,4,8,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89781 : Forces 13 101 10 [1,0,7,0,9,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step152717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152718⟩, True.intro⟩, step152719⟩, True.intro⟩, True.intro⟩, step152720⟩, True.intro⟩, True.intro⟩, step152721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89782 : Forces 13 101 10 [1,0,7,0,0,6,9,4,8,0,3,2] [] Required := by
  refine priced 10006 [(179,p 0x19314918a40c51c628c4d320831a3082),(714,p 0x64c524629044d1483122082),(893,p 0x529434910830e1882),(178,p 0x10840a1082)] ?_
  decide +kernel

theorem step89783 : Forces 13 101 10 [1,0,7,0,0,6,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43180 : Forces 13 101 9 [1,0,7,0,0,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89779⟩, True.intro⟩, step89780⟩, step89781⟩, True.intro⟩, step89782⟩, True.intro⟩, True.intro⟩, step89783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89784 : Forces 13 101 10 [1,0,7,0,0,6,0,4,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step328473 : Forces 13 101 13 [1,9,7,0,0,6,0,4,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step328474 : Forces 13 101 13 [1,9,7,12,0,6,0,4,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0x1931282241cc3462902946),(4,p 0x264a50447398314a),(3,p 0x294a)] ?_
  decide +kernel

theorem step428213 : Forces 13 101 15 [1,9,7,0,12,6,0,4,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442957 : Forces 13 101 16 [1,9,7,14,12,6,0,4,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442958 : Forces 13 101 16 [1,9,7,14,12,6,15,4,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step442959 : Forces 13 101 16 [1,9,7,14,12,6,0,4,15,8,3,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step428214 : Forces 13 101 15 [1,9,7,14,12,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step442957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442958⟩, True.intro⟩, step442959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428215 : Forces 13 101 15 [1,9,7,0,12,6,14,4,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step428216 : Forces 13 101 15 [1,9,7,0,12,6,0,4,14,8,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step394093 : Forces 13 101 14 [1,9,7,0,12,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step428213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428214⟩, True.intro⟩, True.intro⟩, step428215⟩, True.intro⟩, step428216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328475 : Forces 13 101 13 [1,9,7,0,12,6,0,4,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step394093
  decide +kernel

theorem step328476 : Forces 13 101 13 [1,9,7,0,0,6,12,4,0,8,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step328477 : Forces 13 101 13 [1,9,7,0,0,6,0,4,12,8,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step233483 : Forces 13 101 12 [1,9,7,0,0,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step328473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328474⟩, step328475⟩, True.intro⟩, step328476⟩, True.intro⟩, step328477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152722 : Forces 13 101 11 [1,9,7,0,0,6,0,4,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step233483
  decide +kernel

theorem step89785 : Forces 13 101 10 [1,9,7,0,0,6,0,4,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step152722
  decide +kernel

theorem step152723 : Forces 13 101 11 [1,0,7,9,0,6,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step152724 : Forces 13 101 11 [1,10,7,9,0,6,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152725 : Forces 13 101 11 [1,0,7,9,10,6,0,4,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step152726 : Forces 13 101 11 [1,0,7,9,0,6,10,4,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step152727 : Forces 13 101 11 [1,0,7,9,0,6,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step89786 : Forces 13 101 10 [1,0,7,9,0,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152724⟩, True.intro⟩, True.intro⟩, step152725⟩, True.intro⟩, step152726⟩, True.intro⟩, step152727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152728 : Forces 13 101 11 [1,0,7,0,9,6,0,4,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step152729 : Forces 13 101 11 [1,10,7,0,9,6,0,4,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step152730 : Forces 13 101 11 [1,0,7,10,9,6,0,4,0,8,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step152731 : Forces 13 101 11 [1,0,7,0,9,6,10,4,0,8,3,2] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0624e312614929120831a3082),(445,p 0x19312812938d14830e1882),(2444,p 0x10840a1082)] ?_
  decide +kernel

theorem step152732 : Forces 13 101 11 [1,0,7,0,9,6,0,4,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step89787 : Forces 13 101 10 [1,0,7,0,9,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step152728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152729⟩, True.intro⟩, step152730⟩, True.intro⟩, True.intro⟩, step152731⟩, True.intro⟩, step152732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89788 : Forces 13 101 10 [1,0,7,0,0,6,9,4,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89789 : Forces 13 101 10 [1,0,7,0,0,6,0,4,9,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step43181 : Forces 13 101 9 [1,0,7,0,0,6,0,4,0,8,3,2] [] Required := by
  refine splitGap ?_ step89784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89785⟩, True.intro⟩, step89786⟩, step89787⟩, True.intro⟩, step89788⟩, True.intro⟩, step89789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19328 : Forces 13 101 8 [1,0,7,0,0,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43176⟩, True.intro⟩, step43177⟩, step43178⟩, True.intro⟩, step43179⟩, True.intro⟩, step43180⟩, step43181⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
