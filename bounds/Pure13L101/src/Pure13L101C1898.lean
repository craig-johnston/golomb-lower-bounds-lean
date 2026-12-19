import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46039 : Forces 13 101 9 [3,1,0,0,5,6,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step46040 : Forces 13 101 9 [3,1,8,0,5,6,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step46041 : Forces 13 101 9 [3,1,0,8,5,6,0,0,0,0,7,2] [] Required := by
  refine priced 9998 [(476,p 0x32cb2992730839439c834618830c2),(476,p 0x32caa990730839439c82c518828c2),(477,p 0x2e9a239ce),(1428,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step158684 : Forces 13 101 11 [3,1,0,0,5,6,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step158685 : Forces 13 101 11 [3,1,10,0,5,6,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step158686 : Forces 13 101 11 [3,1,0,10,5,6,8,0,0,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x19659290712830941442083c718838c2),(1333,p 0xaa64210),(667,p 0x4a52)] ?_
  decide +kernel

theorem step158687 : Forces 13 101 11 [3,1,0,0,5,6,8,10,0,0,7,2] [] Required := by
  refine priced 9996 [(312,p 0x1964c4a0524e25261292913c718830c2),(1251,p 0x32a92940d1c318818c2),(624,p 0x32992940b1c318818c2),(1250,p 0x4a52)] ?_
  decide +kernel

theorem step338134 : Forces 13 101 13 [3,1,0,0,5,6,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step338135 : Forces 13 101 13 [3,1,12,0,5,6,8,0,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x62944c841c2908),(1,p 0x14a5084202908)] ?_
  decide +kernel

theorem step397891 : Forces 13 101 14 [3,1,0,12,5,6,8,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step397892 : Forces 13 101 14 [3,1,13,12,5,6,8,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step397893 : Forces 13 101 14 [3,1,0,12,5,6,8,13,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step397894 : Forces 13 101 14 [3,1,0,12,5,6,8,0,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step338136 : Forces 13 101 13 [3,1,0,12,5,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step397891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397893⟩, True.intro⟩, step397894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397895 : Forces 13 101 14 [3,1,0,0,5,6,8,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step397896 : Forces 13 101 14 [3,1,13,0,5,6,8,12,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step397897 : Forces 13 101 14 [3,1,0,13,5,6,8,12,10,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step397898 : Forces 13 101 14 [3,1,0,0,5,6,8,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step338137 : Forces 13 101 13 [3,1,0,0,5,6,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step397895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397896⟩, step397897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338138 : Forces 13 101 13 [3,1,0,0,5,6,8,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step242410 : Forces 13 101 12 [3,1,0,0,5,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step338134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338135⟩, step338136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338137⟩, True.intro⟩, step338138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158688 : Forces 13 101 11 [3,1,0,0,5,6,8,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step242410
  decide +kernel

theorem step158689 : Forces 13 101 11 [3,1,0,0,5,6,8,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step94445 : Forces 13 101 10 [3,1,0,0,5,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step158684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158685⟩, step158686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158687⟩, step158688⟩, step158689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46042 : Forces 13 101 9 [3,1,0,0,5,6,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94445
  decide +kernel

theorem step158690 : Forces 13 101 11 [3,1,0,0,5,6,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158691 : Forces 13 101 11 [3,1,10,0,5,6,0,8,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step158692 : Forces 13 101 11 [3,1,0,10,5,6,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step338139 : Forces 13 101 13 [3,1,0,0,5,6,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step338140 : Forces 13 101 13 [3,1,12,0,5,6,10,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step338141 : Forces 13 101 13 [3,1,0,12,5,6,10,8,0,0,7,2] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step397899 : Forces 13 101 14 [3,1,0,0,5,6,10,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step397900 : Forces 13 101 14 [3,1,13,0,5,6,10,8,12,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step397901 : Forces 13 101 14 [3,1,0,13,5,6,10,8,12,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step397902 : Forces 13 101 14 [3,1,0,0,5,6,10,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step338142 : Forces 13 101 13 [3,1,0,0,5,6,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step397899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397900⟩, step397901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338143 : Forces 13 101 13 [3,1,0,0,5,6,10,8,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step242411 : Forces 13 101 12 [3,1,0,0,5,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step338139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338140⟩, step338141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338142⟩, step338143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158693 : Forces 13 101 11 [3,1,0,0,5,6,10,8,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step242411
  decide +kernel

theorem step338144 : Forces 13 101 13 [3,1,0,0,5,6,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step429800 : Forces 13 101 15 [3,1,12,0,5,6,0,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step429801 : Forces 13 101 15 [3,1,12,14,5,6,0,8,10,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step429802 : Forces 13 101 15 [3,1,12,0,5,6,14,8,10,0,7,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c52078c41862083102),(517,p 0xa5282108)] ?_
  decide +kernel

theorem step443474 : Forces 13 101 16 [3,1,12,0,5,6,0,8,10,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443475 : Forces 13 101 16 [3,1,12,15,5,6,0,8,10,14,7,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step443476 : Forces 13 101 16 [3,1,12,0,5,6,15,8,10,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step429803 : Forces 13 101 15 [3,1,12,0,5,6,0,8,10,14,7,2] [] Required := by
  refine splitGap ?_ step443474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443475⟩, True.intro⟩, True.intro⟩, step443476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397903 : Forces 13 101 14 [3,1,12,0,5,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step429800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429801⟩, True.intro⟩, True.intro⟩, step429802⟩, True.intro⟩, True.intro⟩, step429803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338145 : Forces 13 101 13 [3,1,12,0,5,6,0,8,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step397903
  decide +kernel

theorem step338146 : Forces 13 101 13 [3,1,0,12,5,6,0,8,10,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step338147 : Forces 13 101 13 [3,1,0,0,5,6,12,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step397904 : Forces 13 101 14 [3,1,0,0,5,6,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443477 : Forces 13 101 16 [3,1,13,0,5,6,0,8,10,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443478 : Forces 13 101 16 [3,1,13,15,5,6,0,8,10,12,7,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step443479 : Forces 13 101 16 [3,1,13,0,5,6,15,8,10,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step429804 : Forces 13 101 15 [3,1,13,0,5,6,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step443477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443478⟩, True.intro⟩, True.intro⟩, step443479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397905 : Forces 13 101 14 [3,1,13,0,5,6,0,8,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step429804
  decide +kernel

theorem step397906 : Forces 13 101 14 [3,1,0,13,5,6,0,8,10,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step397907 : Forces 13 101 14 [3,1,0,0,5,6,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338148 : Forces 13 101 13 [3,1,0,0,5,6,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step397904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397905⟩, step397906⟩, True.intro⟩, True.intro⟩, step397907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242412 : Forces 13 101 12 [3,1,0,0,5,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step338144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338145⟩, step338146⟩, True.intro⟩, True.intro⟩, step338147⟩, True.intro⟩, True.intro⟩, step338148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158694 : Forces 13 101 11 [3,1,0,0,5,6,0,8,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step242412
  decide +kernel

theorem step338149 : Forces 13 101 13 [3,1,0,0,5,6,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step338150 : Forces 13 101 13 [3,1,12,0,5,6,0,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step338151 : Forces 13 101 13 [3,1,0,12,5,6,0,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step397908 : Forces 13 101 14 [3,1,0,0,5,6,12,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step397909 : Forces 13 101 14 [3,1,13,0,5,6,12,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step397910 : Forces 13 101 14 [3,1,0,13,5,6,12,8,0,10,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step397911 : Forces 13 101 14 [3,1,0,0,5,6,12,8,13,10,7,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step338152 : Forces 13 101 13 [3,1,0,0,5,6,12,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step397908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397909⟩, step397910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397912 : Forces 13 101 14 [3,1,0,0,5,6,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step397913 : Forces 13 101 14 [3,1,13,0,5,6,0,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429805 : Forces 13 101 15 [3,1,0,13,5,6,0,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429806 : Forces 13 101 15 [3,1,14,13,5,6,0,8,12,10,7,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step429807 : Forces 13 101 15 [3,1,0,13,5,6,14,8,12,10,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step397914 : Forces 13 101 14 [3,1,0,13,5,6,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step429805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397915 : Forces 13 101 14 [3,1,0,0,5,6,13,8,12,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step338153 : Forces 13 101 13 [3,1,0,0,5,6,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step397912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397913⟩, step397914⟩, True.intro⟩, True.intro⟩, step397915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242413 : Forces 13 101 12 [3,1,0,0,5,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step338149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338150⟩, step338151⟩, True.intro⟩, True.intro⟩, step338152⟩, True.intro⟩, step338153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158695 : Forces 13 101 11 [3,1,0,0,5,6,0,8,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step242413
  decide +kernel

theorem step94446 : Forces 13 101 10 [3,1,0,0,5,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step158690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158691⟩, step158692⟩, True.intro⟩, True.intro⟩, step158693⟩, True.intro⟩, step158694⟩, step158695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46043 : Forces 13 101 9 [3,1,0,0,5,6,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94446
  decide +kernel

theorem step158696 : Forces 13 101 11 [3,1,0,0,5,6,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step158697 : Forces 13 101 11 [3,1,10,0,5,6,0,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step158698 : Forces 13 101 11 [3,1,0,10,5,6,0,0,8,0,7,2] [] Required := by
  refine priced 9999 [(556,p 0x19314932a92730939441c834618830c2),(277,p 0x19314932992730839439c834618830c2),(834,p 0xa52839ce),(1111,p 0x5294)] ?_
  decide +kernel

theorem step338154 : Forces 13 101 13 [3,1,0,0,5,6,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step338155 : Forces 13 101 13 [3,1,12,0,5,6,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step397916 : Forces 13 101 14 [3,1,0,12,5,6,10,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step397917 : Forces 13 101 14 [3,1,13,12,5,6,10,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step397918 : Forces 13 101 14 [3,1,0,12,5,6,10,13,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step397919 : Forces 13 101 14 [3,1,0,12,5,6,10,0,8,13,7,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step338156 : Forces 13 101 13 [3,1,0,12,5,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step397916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397918⟩, True.intro⟩, step397919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397920 : Forces 13 101 14 [3,1,0,0,5,6,10,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step443480 : Forces 13 101 16 [3,1,13,0,5,6,10,12,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443481 : Forces 13 101 16 [3,1,13,15,5,6,10,12,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step443482 : Forces 13 101 16 [3,1,13,0,5,6,10,12,8,15,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step429808 : Forces 13 101 15 [3,1,13,0,5,6,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step443480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397921 : Forces 13 101 14 [3,1,13,0,5,6,10,12,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step429808
  decide +kernel

theorem step397922 : Forces 13 101 14 [3,1,0,13,5,6,10,12,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step397923 : Forces 13 101 14 [3,1,0,0,5,6,10,12,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step338157 : Forces 13 101 13 [3,1,0,0,5,6,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step397920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397921⟩, step397922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338158 : Forces 13 101 13 [3,1,0,0,5,6,10,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step242414 : Forces 13 101 12 [3,1,0,0,5,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step338154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338155⟩, step338156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338157⟩, True.intro⟩, step338158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158699 : Forces 13 101 11 [3,1,0,0,5,6,10,0,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step242414
  decide +kernel

theorem step338159 : Forces 13 101 13 [3,1,0,0,5,6,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step429809 : Forces 13 101 15 [3,1,12,0,5,6,0,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step429810 : Forces 13 101 15 [3,1,12,14,5,6,0,10,8,0,7,2] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c8),(666,p 0x3262924c839839ca)] ?_
  decide +kernel

theorem step429811 : Forces 13 101 15 [3,1,12,0,5,6,14,10,8,0,7,2] [] Required := by
  refine priced 5002 [(345,p 0xc98a48c52078c41862083102),(517,p 0xa5282108)] ?_
  decide +kernel

theorem step443483 : Forces 13 101 16 [3,1,12,0,5,6,0,10,8,14,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443484 : Forces 13 101 16 [3,1,12,15,5,6,0,10,8,14,7,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step443485 : Forces 13 101 16 [3,1,12,0,5,6,15,10,8,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step429812 : Forces 13 101 15 [3,1,12,0,5,6,0,10,8,14,7,2] [] Required := by
  refine splitGap ?_ step443483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443484⟩, True.intro⟩, True.intro⟩, step443485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397924 : Forces 13 101 14 [3,1,12,0,5,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step429809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429810⟩, True.intro⟩, True.intro⟩, step429811⟩, True.intro⟩, True.intro⟩, step429812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338160 : Forces 13 101 13 [3,1,12,0,5,6,0,10,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step397924
  decide +kernel

theorem step338161 : Forces 13 101 13 [3,1,0,12,5,6,0,10,8,0,7,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step338162 : Forces 13 101 13 [3,1,0,0,5,6,12,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step397925 : Forces 13 101 14 [3,1,0,0,5,6,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step443486 : Forces 13 101 16 [3,1,13,0,5,6,0,10,8,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step443487 : Forces 13 101 16 [3,1,13,15,5,6,0,10,8,12,7,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step443488 : Forces 13 101 16 [3,1,13,0,5,6,15,10,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step429813 : Forces 13 101 15 [3,1,13,0,5,6,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step443486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443487⟩, True.intro⟩, True.intro⟩, step443488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397926 : Forces 13 101 14 [3,1,13,0,5,6,0,10,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step429813
  decide +kernel

theorem step397927 : Forces 13 101 14 [3,1,0,13,5,6,0,10,8,12,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step397928 : Forces 13 101 14 [3,1,0,0,5,6,13,10,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step338163 : Forces 13 101 13 [3,1,0,0,5,6,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step397925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397926⟩, step397927⟩, True.intro⟩, True.intro⟩, step397928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242415 : Forces 13 101 12 [3,1,0,0,5,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step338159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338160⟩, step338161⟩, True.intro⟩, True.intro⟩, step338162⟩, True.intro⟩, True.intro⟩, step338163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158700 : Forces 13 101 11 [3,1,0,0,5,6,0,10,8,0,7,2] [] Required := by
  refine advance 4 6 ?_ step242415
  decide +kernel

theorem step338164 : Forces 13 101 13 [3,1,0,0,5,6,0,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step338165 : Forces 13 101 13 [3,1,12,0,5,6,0,0,8,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x113c73982908)] ?_
  decide +kernel

theorem step338166 : Forces 13 101 13 [3,1,0,12,5,6,0,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step338167 : Forces 13 101 13 [3,1,0,0,5,6,12,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step397929 : Forces 13 101 14 [3,1,0,0,5,6,0,12,8,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step397930 : Forces 13 101 14 [3,1,13,0,5,6,0,12,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step397931 : Forces 13 101 14 [3,1,0,13,5,6,0,12,8,10,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step397932 : Forces 13 101 14 [3,1,0,0,5,6,13,12,8,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step338168 : Forces 13 101 13 [3,1,0,0,5,6,0,12,8,10,7,2] [] Required := by
  refine splitGap ?_ step397929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397930⟩, step397931⟩, True.intro⟩, True.intro⟩, step397932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242416 : Forces 13 101 12 [3,1,0,0,5,6,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step338164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338165⟩, step338166⟩, True.intro⟩, True.intro⟩, step338167⟩, step338168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158701 : Forces 13 101 11 [3,1,0,0,5,6,0,0,8,10,7,2] [] Required := by
  refine advance 4 6 ?_ step242416
  decide +kernel

theorem step94447 : Forces 13 101 10 [3,1,0,0,5,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step158696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158697⟩, step158698⟩, True.intro⟩, True.intro⟩, step158699⟩, step158700⟩, True.intro⟩, step158701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46044 : Forces 13 101 9 [3,1,0,0,5,6,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step94447
  decide +kernel

theorem step158702 : Forces 13 101 11 [3,1,0,0,5,6,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step158703 : Forces 13 101 11 [3,1,10,0,5,6,0,0,0,8,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step158704 : Forces 13 101 11 [3,1,0,10,5,6,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step158705 : Forces 13 101 11 [3,1,0,0,5,6,10,0,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x2e990838d1c318818c2),(1,p 0x2a890838d1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step338169 : Forces 13 101 13 [3,1,0,0,5,6,0,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step338170 : Forces 13 101 13 [3,1,12,0,5,6,0,10,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step338171 : Forces 13 101 13 [3,1,0,12,5,6,0,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step338172 : Forces 13 101 13 [3,1,0,0,5,6,12,10,0,8,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step397933 : Forces 13 101 14 [3,1,0,0,5,6,0,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step397934 : Forces 13 101 14 [3,1,13,0,5,6,0,10,12,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429814 : Forces 13 101 15 [3,1,0,13,5,6,0,10,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429815 : Forces 13 101 15 [3,1,14,13,5,6,0,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429816 : Forces 13 101 15 [3,1,0,13,5,6,14,10,12,8,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step397935 : Forces 13 101 14 [3,1,0,13,5,6,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step429814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397936 : Forces 13 101 14 [3,1,0,0,5,6,13,10,12,8,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step338173 : Forces 13 101 13 [3,1,0,0,5,6,0,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step397933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397934⟩, step397935⟩, True.intro⟩, True.intro⟩, step397936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242417 : Forces 13 101 12 [3,1,0,0,5,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step338169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338170⟩, step338171⟩, True.intro⟩, True.intro⟩, step338172⟩, True.intro⟩, step338173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158706 : Forces 13 101 11 [3,1,0,0,5,6,0,10,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step242417
  decide +kernel

theorem step158707 : Forces 13 101 11 [3,1,0,0,5,6,0,0,10,8,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step94448 : Forces 13 101 10 [3,1,0,0,5,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step158702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158703⟩, step158704⟩, True.intro⟩, True.intro⟩, step158705⟩, step158706⟩, step158707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46045 : Forces 13 101 9 [3,1,0,0,5,6,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step94448
  decide +kernel

theorem step20250 : Forces 13 101 8 [3,1,0,0,5,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46040⟩, step46041⟩, True.intro⟩, True.intro⟩, step46042⟩, step46043⟩, step46044⟩, step46045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20251 : Forces 13 101 8 [3,1,0,0,5,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step20252 : Forces 13 101 8 [3,1,7,0,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 9998 [(119,p 0xcb2caa520e4c931478c41862082902),(119,p 0xcb2caa520e4c931468a41852082902),(119,p 0xcb2caa520e4c831468a41852082902),(238,p 0xcb2caa4a0e44831468a41852082902),(238,p 0xcb2caa4a0e44731468a41852082902),(238,p 0xcb2aaa4a0e44731468a41852082902),(2024,p 0x6554c8420318c),(595,p 0x5294)] ?_
  decide +kernel

theorem step20253 : Forces 13 101 8 [3,1,0,7,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step46046 : Forces 13 101 9 [3,1,0,0,5,7,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step46047 : Forces 13 101 9 [3,1,8,0,5,7,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46048 : Forces 13 101 9 [3,1,0,8,5,7,6,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step46049 : Forces 13 101 9 [3,1,0,0,5,7,6,8,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step94449 : Forces 13 101 10 [3,1,0,0,5,7,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step94450 : Forces 13 101 10 [3,1,9,0,5,7,6,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step94451 : Forces 13 101 10 [3,1,0,9,5,7,6,0,8,0,0,2] [] Required := by
  refine priced 4998 [(128,p 0x32c98a499310716830a4144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step94452 : Forces 13 101 10 [3,1,0,0,5,7,6,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step94453 : Forces 13 101 10 [3,1,0,0,5,7,6,0,8,9,0,2] [] Required := by
  refine priced 10002 [(342,p 0x3262d4316932620e29061482933c718838c2),(85,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x64c5a8990838d1c318818c2),(513,p 0x64c5a8990838b1c318818c2),(513,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step158708 : Forces 13 101 11 [3,1,0,0,5,7,6,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step158709 : Forces 13 101 11 [3,1,10,0,5,7,6,0,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158710 : Forces 13 101 11 [3,1,0,10,5,7,6,0,8,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a4992907128309414420834618830c2),(277,p 0x64c524c928389418420a34618830c2),(1945,p 0x5294)] ?_
  decide +kernel

theorem step158711 : Forces 13 101 11 [3,1,0,0,5,7,6,10,8,0,9,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step158712 : Forces 13 101 11 [3,1,0,0,5,7,6,0,8,10,9,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step94454 : Forces 13 101 10 [3,1,0,0,5,7,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step158708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158709⟩, step158710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158711⟩, True.intro⟩, step158712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46050 : Forces 13 101 9 [3,1,0,0,5,7,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step94449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94450⟩, step94451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94452⟩, True.intro⟩, step94453⟩, step94454⟩, True.intro⟩
  decide +kernel

theorem step46051 : Forces 13 101 9 [3,1,0,0,5,7,6,0,0,8,0,2] [] Required := by
  refine priced 10000 [(154,p 0x64c5a8cb2620e2d061482913c718838c2),(102,p 0x64c5a8cb2620e29061482913c718838c2),(154,p 0x64c5a8cb2620e29061482913c718830c2),(205,p 0x19316a32990838d1c318818c2),(308,p 0x19316a2a890838d1c318818c2),(821,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step94455 : Forces 13 101 10 [3,1,0,0,5,7,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step94456 : Forces 13 101 10 [3,1,9,0,5,7,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94457 : Forces 13 101 10 [3,1,0,9,5,7,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x6574c941c420c24418820c2),(1666,p 0xaa64210)] ?_
  decide +kernel

theorem step94458 : Forces 13 101 10 [3,1,0,0,5,7,6,9,0,0,8,2] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242418 : Forces 13 101 12 [3,1,0,0,5,7,6,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step242419 : Forces 13 101 12 [3,1,11,0,5,7,6,0,9,0,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242420 : Forces 13 101 12 [3,1,0,11,5,7,6,0,9,0,8,2] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step242421 : Forces 13 101 12 [3,1,0,0,5,7,6,11,9,0,8,2] [] Required := by
  refine priced 9999 [(476,p 0xc98a48c520628e314614a2933c718838c2),(476,p 0xc94a48b1c318818c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step242422 : Forces 13 101 12 [3,1,0,0,5,7,6,0,9,11,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step158713 : Forces 13 101 11 [3,1,0,0,5,7,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step242418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242419⟩, step242420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242421⟩, True.intro⟩, step242422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94459 : Forces 13 101 10 [3,1,0,0,5,7,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158713
  decide +kernel

theorem step94460 : Forces 13 101 10 [3,1,0,0,5,7,6,0,0,9,8,2] [] Required := by
  refine priced 10001 [(667,p 0x5d3210710830d1c318818c2),(2666,p 0x2a890838b1c318818c2),(667,p 0x1544841c2908),(667,p 0x4c84202908)] ?_
  decide +kernel

theorem step46052 : Forces 13 101 9 [3,1,0,0,5,7,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step94455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94456⟩, step94457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94458⟩, step94459⟩, step94460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20254 : Forces 13 101 8 [3,1,0,0,5,7,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46047⟩, step46048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46049⟩, step46050⟩, step46051⟩, step46052⟩, True.intro⟩
  decide +kernel

theorem step46053 : Forces 13 101 9 [3,1,0,0,5,0,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step46054 : Forces 13 101 9 [3,1,8,0,5,0,6,7,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65964a4a0524e44831468a41852082902),(1,p 0x65954a4a04a4e44831458a41852082102),(3,p 0x195494a4318c)] ?_
  decide +kernel

theorem step46055 : Forces 13 101 9 [3,1,0,8,5,0,6,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step46056 : Forces 13 101 9 [3,1,0,0,5,8,6,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step46057 : Forces 13 101 9 [3,1,0,0,5,0,6,7,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step94461 : Forces 13 101 10 [3,1,0,0,5,0,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94462 : Forces 13 101 10 [3,1,9,0,5,0,6,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step94463 : Forces 13 101 10 [3,1,0,9,5,0,6,7,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step94464 : Forces 13 101 10 [3,1,0,0,5,9,6,7,0,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94465 : Forces 13 101 10 [3,1,0,0,5,0,6,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step158714 : Forces 13 101 11 [3,1,0,0,5,0,6,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158715 : Forces 13 101 11 [3,1,10,0,5,0,6,7,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158716 : Forces 13 101 11 [3,1,0,10,5,0,6,7,0,8,9,2] [] Required := by
  refine priced 9999 [(222,p 0x64c4a0524e4c831441882c518828c2),(222,p 0x64c4a0524e44831441882c518828c2),(445,p 0x64a4a0524e44831441882c518828c2),(222,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step158717 : Forces 13 101 11 [3,1,0,0,5,10,6,7,0,8,9,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step158718 : Forces 13 101 11 [3,1,0,0,5,0,6,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step94466 : Forces 13 101 10 [3,1,0,0,5,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step158714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158715⟩, step158716⟩, True.intro⟩, step158717⟩, True.intro⟩, True.intro⟩, step158718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46058 : Forces 13 101 9 [3,1,0,0,5,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step94461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94462⟩, step94463⟩, True.intro⟩, step94464⟩, True.intro⟩, True.intro⟩, step94465⟩, True.intro⟩, step94466⟩, True.intro⟩
  decide +kernel

theorem step94467 : Forces 13 101 10 [3,1,0,0,5,0,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94468 : Forces 13 101 10 [3,1,9,0,5,0,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94469 : Forces 13 101 10 [3,1,0,9,5,0,6,7,0,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step94470 : Forces 13 101 10 [3,1,0,0,5,9,6,7,0,0,8,2] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step94471 : Forces 13 101 10 [3,1,0,0,5,0,6,7,9,0,8,2] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step242423 : Forces 13 101 12 [3,1,0,0,5,0,6,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step429817 : Forces 13 101 15 [3,1,11,0,5,0,6,7,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step429818 : Forces 13 101 15 [3,1,11,14,5,0,6,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step429819 : Forces 13 101 15 [3,1,11,0,5,14,6,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step448956 : Forces 13 101 17 [3,1,11,0,5,0,6,7,14,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448957 : Forces 13 101 17 [3,1,11,16,5,0,6,7,14,9,8,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step448958 : Forces 13 101 17 [3,1,11,0,5,16,6,7,14,9,8,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step443489 : Forces 13 101 16 [3,1,11,0,5,0,6,7,14,9,8,2] [] Required := by
  refine splitGap ?_ step448956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448957⟩, True.intro⟩, step448958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429820 : Forces 13 101 15 [3,1,11,0,5,0,6,7,14,9,8,2] [] Required := by
  refine advance 0 3 ?_ step443489
  decide +kernel

theorem step397937 : Forces 13 101 14 [3,1,11,0,5,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step429817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429818⟩, True.intro⟩, step429819⟩, True.intro⟩, True.intro⟩, step429820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338174 : Forces 13 101 13 [3,1,11,0,5,0,6,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step397937
  decide +kernel

theorem step242424 : Forces 13 101 12 [3,1,11,0,5,0,6,7,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step338174
  decide +kernel

theorem step338175 : Forces 13 101 13 [3,1,0,11,5,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338176 : Forces 13 101 13 [3,1,12,11,5,0,6,7,0,9,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step338177 : Forces 13 101 13 [3,1,0,11,5,12,6,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step338178 : Forces 13 101 13 [3,1,0,11,5,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242425 : Forces 13 101 12 [3,1,0,11,5,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step338175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338176⟩, True.intro⟩, True.intro⟩, step338177⟩, True.intro⟩, True.intro⟩, step338178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242426 : Forces 13 101 12 [3,1,0,0,5,11,6,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step242427 : Forces 13 101 12 [3,1,0,0,5,0,6,7,11,9,8,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step158719 : Forces 13 101 11 [3,1,0,0,5,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step242423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242424⟩, step242425⟩, True.intro⟩, step242426⟩, True.intro⟩, True.intro⟩, step242427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94472 : Forces 13 101 10 [3,1,0,0,5,0,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158719
  decide +kernel

theorem step46059 : Forces 13 101 9 [3,1,0,0,5,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step94467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94468⟩, step94469⟩, True.intro⟩, step94470⟩, True.intro⟩, True.intro⟩, step94471⟩, step94472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20255 : Forces 13 101 8 [3,1,0,0,5,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46054⟩, step46055⟩, True.intro⟩, step46056⟩, True.intro⟩, True.intro⟩, step46057⟩, step46058⟩, step46059⟩, True.intro⟩
  decide +kernel

end Pure13L101
