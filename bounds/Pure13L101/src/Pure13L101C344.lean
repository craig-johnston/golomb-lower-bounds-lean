import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58358 : Forces 13 101 10 [1,5,8,0,0,2,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step58359 : Forces 13 101 10 [1,5,8,9,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x6574d120e61a3148),(1,p 0x6534d120e61a3148)] ?_
  decide +kernel

theorem step58360 : Forces 13 101 10 [1,5,8,0,9,2,0,0,0,0,4,3] [] Required := by
  refine priced 10000 [(625,p 0x32cb2992730839468c41862083102),(937,p 0x174d13c73982108),(1563,p 0x154d13c73982108),(937,p 0xaa64210)] ?_
  decide +kernel

theorem step58361 : Forces 13 101 10 [1,5,8,0,0,2,9,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step110664 : Forces 13 101 11 [1,5,8,0,0,2,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step110665 : Forces 13 101 11 [1,5,8,10,0,2,0,9,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step110666 : Forces 13 101 11 [1,5,8,0,10,2,0,9,0,0,4,3] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step110667 : Forces 13 101 11 [1,5,8,0,0,2,10,9,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step177695 : Forces 13 101 12 [1,5,8,0,0,2,0,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step177696 : Forces 13 101 12 [1,5,8,11,0,2,0,9,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177697 : Forces 13 101 12 [1,5,8,0,11,2,0,9,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step177698 : Forces 13 101 12 [1,5,8,0,0,2,11,9,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step177699 : Forces 13 101 12 [1,5,8,0,0,2,0,9,10,11,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110668 : Forces 13 101 11 [1,5,8,0,0,2,0,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step177695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177696⟩, step177697⟩, True.intro⟩, step177698⟩, True.intro⟩, True.intro⟩, step177699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110669 : Forces 13 101 11 [1,5,8,0,0,2,0,9,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step58362 : Forces 13 101 10 [1,5,8,0,0,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step110664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110665⟩, step110666⟩, True.intro⟩, step110667⟩, True.intro⟩, step110668⟩, step110669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110670 : Forces 13 101 11 [1,5,8,0,0,2,0,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step177700 : Forces 13 101 12 [1,5,8,10,0,2,0,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step177701 : Forces 13 101 12 [1,5,8,10,11,2,0,0,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step177702 : Forces 13 101 12 [1,5,8,10,0,2,11,0,9,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step265588 : Forces 13 101 13 [1,5,8,10,0,2,0,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265589 : Forces 13 101 13 [1,5,8,10,12,2,0,11,9,0,4,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step265590 : Forces 13 101 13 [1,5,8,10,0,2,12,11,9,0,4,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step265591 : Forces 13 101 13 [1,5,8,10,0,2,0,11,9,12,4,3] [] Required := by
  refine priced 10000 [(476,p 0x1320e61a3148),(1905,p 0x1120e61a3148)] ?_
  decide +kernel

theorem step177703 : Forces 13 101 12 [1,5,8,10,0,2,0,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step265588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265589⟩, True.intro⟩, step265590⟩, True.intro⟩, True.intro⟩, step265591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177704 : Forces 13 101 12 [1,5,8,10,0,2,0,0,9,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step110671 : Forces 13 101 11 [1,5,8,10,0,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step177700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177701⟩, True.intro⟩, step177702⟩, step177703⟩, True.intro⟩, step177704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110672 : Forces 13 101 11 [1,5,8,0,10,2,0,0,9,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x14a5113c73982108),(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step110673 : Forces 13 101 11 [1,5,8,0,0,2,10,0,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step177705 : Forces 13 101 12 [1,5,8,0,0,2,0,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step177706 : Forces 13 101 12 [1,5,8,11,0,2,0,10,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step177707 : Forces 13 101 12 [1,5,8,0,11,2,0,10,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step177708 : Forces 13 101 12 [1,5,8,0,0,2,11,10,9,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step177709 : Forces 13 101 12 [1,5,8,0,0,2,0,10,9,11,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110674 : Forces 13 101 11 [1,5,8,0,0,2,0,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step177705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177706⟩, step177707⟩, True.intro⟩, step177708⟩, True.intro⟩, True.intro⟩, step177709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110675 : Forces 13 101 11 [1,5,8,0,0,2,0,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step58363 : Forces 13 101 10 [1,5,8,0,0,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step110670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110671⟩, step110672⟩, True.intro⟩, step110673⟩, step110674⟩, True.intro⟩, step110675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58364 : Forces 13 101 10 [1,5,8,0,0,2,0,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step26827 : Forces 13 101 9 [1,5,8,0,0,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step58358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58359⟩, step58360⟩, True.intro⟩, step58361⟩, step58362⟩, step58363⟩, step58364⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
