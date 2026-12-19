import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44521 : Forces 13 101 9 [2,1,0,0,5,0,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44522 : Forces 13 101 9 [2,1,8,0,5,0,0,7,0,0,6,4] [] Required := by
  refine priced 9999 [(444,p 0x32c98941344731468a41852082902),(667,p 0x32a92941344731468a41852082902),(3333,p 0x1525291e318c)] ?_
  decide +kernel

theorem step44523 : Forces 13 101 9 [2,1,0,8,5,0,0,7,0,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step91769 : Forces 13 101 10 [2,1,0,0,5,8,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step91770 : Forces 13 101 10 [2,1,9,0,5,8,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91771 : Forces 13 101 10 [2,1,0,9,5,8,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step91772 : Forces 13 101 10 [2,1,0,0,5,8,9,7,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237027 : Forces 13 101 12 [2,1,0,0,5,8,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237028 : Forces 13 101 12 [2,1,11,0,5,8,0,7,9,0,6,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step237029 : Forces 13 101 12 [2,1,0,11,5,8,0,7,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step332504 : Forces 13 101 13 [2,1,0,0,5,8,11,7,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332505 : Forces 13 101 13 [2,1,12,0,5,8,11,7,9,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332506 : Forces 13 101 13 [2,1,0,12,5,8,11,7,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332507 : Forces 13 101 13 [2,1,0,0,5,8,11,7,9,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step237030 : Forces 13 101 12 [2,1,0,0,5,8,11,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step332504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332505⟩, step332506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332508 : Forces 13 101 13 [2,1,0,0,5,8,0,7,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332509 : Forces 13 101 13 [2,1,12,0,5,8,0,7,9,11,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332510 : Forces 13 101 13 [2,1,0,12,5,8,0,7,9,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step332511 : Forces 13 101 13 [2,1,0,0,5,8,12,7,9,11,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step237031 : Forces 13 101 12 [2,1,0,0,5,8,0,7,9,11,6,4] [] Required := by
  refine splitGap ?_ step332508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332509⟩, step332510⟩, True.intro⟩, True.intro⟩, step332511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155153 : Forces 13 101 11 [2,1,0,0,5,8,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step237027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237028⟩, step237029⟩, True.intro⟩, True.intro⟩, step237030⟩, True.intro⟩, True.intro⟩, step237031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91773 : Forces 13 101 10 [2,1,0,0,5,8,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155153
  decide +kernel

theorem step237032 : Forces 13 101 12 [2,1,0,0,5,8,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237033 : Forces 13 101 12 [2,1,11,0,5,8,0,7,0,9,6,4] [] Required := by
  refine priced 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step332512 : Forces 13 101 13 [2,1,0,11,5,8,0,7,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332513 : Forces 13 101 13 [2,1,12,11,5,8,0,7,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332514 : Forces 13 101 13 [2,1,0,11,5,8,12,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step332515 : Forces 13 101 13 [2,1,0,11,5,8,0,7,12,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step237034 : Forces 13 101 12 [2,1,0,11,5,8,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step332512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332514⟩, True.intro⟩, step332515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237035 : Forces 13 101 12 [2,1,0,0,5,8,11,7,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step332516 : Forces 13 101 13 [2,1,0,0,5,8,0,7,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332517 : Forces 13 101 13 [2,1,12,0,5,8,0,7,11,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step428983 : Forces 13 101 15 [2,1,0,12,5,8,0,7,11,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step428984 : Forces 13 101 15 [2,1,14,12,5,8,0,7,11,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step428985 : Forces 13 101 15 [2,1,0,12,5,8,14,7,11,9,6,4] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step395743 : Forces 13 101 14 [2,1,0,12,5,8,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step428983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332518 : Forces 13 101 13 [2,1,0,12,5,8,0,7,11,9,6,4] [] Required := by
  refine advance 4 6 ?_ step395743
  decide +kernel

theorem step332519 : Forces 13 101 13 [2,1,0,0,5,8,12,7,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step237036 : Forces 13 101 12 [2,1,0,0,5,8,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step332516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332517⟩, step332518⟩, True.intro⟩, True.intro⟩, step332519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155154 : Forces 13 101 11 [2,1,0,0,5,8,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step237032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237033⟩, step237034⟩, True.intro⟩, True.intro⟩, step237035⟩, True.intro⟩, step237036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91774 : Forces 13 101 10 [2,1,0,0,5,8,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155154
  decide +kernel

theorem step44524 : Forces 13 101 9 [2,1,0,0,5,8,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step91769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91770⟩, step91771⟩, True.intro⟩, True.intro⟩, step91772⟩, True.intro⟩, step91773⟩, step91774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91775 : Forces 13 101 10 [2,1,0,0,5,0,8,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91776 : Forces 13 101 10 [2,1,9,0,5,0,8,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91777 : Forces 13 101 10 [2,1,0,9,5,0,8,7,0,0,6,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step237037 : Forces 13 101 12 [2,1,0,0,5,9,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237038 : Forces 13 101 12 [2,1,11,0,5,9,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step237039 : Forces 13 101 12 [2,1,0,11,5,9,8,7,0,0,6,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step237040 : Forces 13 101 12 [2,1,0,0,5,9,8,7,11,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x326292314816a39134618830c2),(833,p 0xc94a48b1c318818c2),(278,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step237041 : Forces 13 101 12 [2,1,0,0,5,9,8,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155155 : Forces 13 101 11 [2,1,0,0,5,9,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step237037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237038⟩, step237039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237040⟩, step237041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91778 : Forces 13 101 10 [2,1,0,0,5,9,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155155
  decide +kernel

theorem step91779 : Forces 13 101 10 [2,1,0,0,5,0,8,7,9,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step91780 : Forces 13 101 10 [2,1,0,0,5,0,8,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step44525 : Forces 13 101 9 [2,1,0,0,5,0,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step91775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91776⟩, step91777⟩, True.intro⟩, step91778⟩, True.intro⟩, True.intro⟩, step91779⟩, step91780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91781 : Forces 13 101 10 [2,1,0,0,5,0,0,7,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step91782 : Forces 13 101 10 [2,1,9,0,5,0,0,7,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91783 : Forces 13 101 10 [2,1,0,9,5,0,0,7,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step237042 : Forces 13 101 12 [2,1,0,0,5,9,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237043 : Forces 13 101 12 [2,1,11,0,5,9,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step237044 : Forces 13 101 12 [2,1,0,11,5,9,0,7,8,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237045 : Forces 13 101 12 [2,1,0,0,5,9,11,7,8,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step237046 : Forces 13 101 12 [2,1,0,0,5,9,0,7,8,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step155156 : Forces 13 101 11 [2,1,0,0,5,9,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step237042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237043⟩, step237044⟩, True.intro⟩, True.intro⟩, step237045⟩, True.intro⟩, True.intro⟩, step237046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91784 : Forces 13 101 10 [2,1,0,0,5,9,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155156
  decide +kernel

theorem step91785 : Forces 13 101 10 [2,1,0,0,5,0,9,7,8,0,6,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40a51c992628f34618828c2),(3,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step91786 : Forces 13 101 10 [2,1,0,0,5,0,0,7,8,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44526 : Forces 13 101 9 [2,1,0,0,5,0,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step91781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91782⟩, step91783⟩, True.intro⟩, step91784⟩, step91785⟩, True.intro⟩, True.intro⟩, step91786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91787 : Forces 13 101 10 [2,1,0,0,5,0,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step91788 : Forces 13 101 10 [2,1,9,0,5,0,0,7,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91789 : Forces 13 101 10 [2,1,0,9,5,0,0,7,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step91790 : Forces 13 101 10 [2,1,0,0,5,9,0,7,0,8,6,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step237047 : Forces 13 101 12 [2,1,0,0,5,0,9,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237048 : Forces 13 101 12 [2,1,11,0,5,0,9,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237049 : Forces 13 101 12 [2,1,0,11,5,0,9,7,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237050 : Forces 13 101 12 [2,1,0,0,5,11,9,7,0,8,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237051 : Forces 13 101 12 [2,1,0,0,5,0,9,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step155157 : Forces 13 101 11 [2,1,0,0,5,0,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step237047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237048⟩, step237049⟩, True.intro⟩, step237050⟩, True.intro⟩, True.intro⟩, step237051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91791 : Forces 13 101 10 [2,1,0,0,5,0,9,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155157
  decide +kernel

theorem step91792 : Forces 13 101 10 [2,1,0,0,5,0,0,7,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step44527 : Forces 13 101 9 [2,1,0,0,5,0,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step91787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91788⟩, step91789⟩, True.intro⟩, step91790⟩, step91791⟩, True.intro⟩, step91792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19789 : Forces 13 101 8 [2,1,0,0,5,0,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step44521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44522⟩, step44523⟩, True.intro⟩, step44524⟩, step44525⟩, True.intro⟩, step44526⟩, step44527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44528 : Forces 13 101 9 [2,1,0,0,5,0,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step44529 : Forces 13 101 9 [2,1,8,0,5,0,0,0,7,0,6,4] [] Required := by
  refine priced 10000 [(1111,p 0x3262925d344731468a41852082902),(1111,p 0x294a2279a318a),(556,p 0x2279a318a)] ?_
  decide +kernel

theorem step44530 : Forces 13 101 9 [2,1,0,8,5,0,0,0,7,0,6,4] [] Required := by
  refine priced 10000 [(278,p 0x3262926554c831439882c518828c2),(833,p 0x3262925d344831439882c518828c2),(278,p 0x294a2279a318a),(278,p 0x294a1e318c)] ?_
  decide +kernel

theorem step91793 : Forces 13 101 10 [2,1,0,0,5,8,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91794 : Forces 13 101 10 [2,1,9,0,5,8,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91795 : Forces 13 101 10 [2,1,0,9,5,8,0,0,7,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730839439c834618830c2),(834,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step237052 : Forces 13 101 12 [2,1,0,0,5,8,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237053 : Forces 13 101 12 [2,1,11,0,5,8,9,0,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step332520 : Forces 13 101 13 [2,1,0,11,5,8,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332521 : Forces 13 101 13 [2,1,12,11,5,8,9,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332522 : Forces 13 101 13 [2,1,0,11,5,8,9,12,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332523 : Forces 13 101 13 [2,1,0,11,5,8,9,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237054 : Forces 13 101 12 [2,1,0,11,5,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332522⟩, True.intro⟩, step332523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332524 : Forces 13 101 13 [2,1,0,0,5,8,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332525 : Forces 13 101 13 [2,1,12,0,5,8,9,11,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332526 : Forces 13 101 13 [2,1,0,12,5,8,9,11,7,0,6,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step332527 : Forces 13 101 13 [2,1,0,0,5,8,9,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237055 : Forces 13 101 12 [2,1,0,0,5,8,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step332524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332525⟩, step332526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237056 : Forces 13 101 12 [2,1,0,0,5,8,9,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155158 : Forces 13 101 11 [2,1,0,0,5,8,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237053⟩, step237054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237055⟩, True.intro⟩, step237056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91796 : Forces 13 101 10 [2,1,0,0,5,8,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155158
  decide +kernel

theorem step237057 : Forces 13 101 12 [2,1,0,0,5,8,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237058 : Forces 13 101 12 [2,1,11,0,5,8,0,9,7,0,6,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step237059 : Forces 13 101 12 [2,1,0,11,5,8,0,9,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step332528 : Forces 13 101 13 [2,1,0,0,5,8,11,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332529 : Forces 13 101 13 [2,1,12,0,5,8,11,9,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332530 : Forces 13 101 13 [2,1,0,12,5,8,11,9,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332531 : Forces 13 101 13 [2,1,0,0,5,8,11,9,7,12,6,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step237060 : Forces 13 101 12 [2,1,0,0,5,8,11,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step332528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332529⟩, step332530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332532 : Forces 13 101 13 [2,1,0,0,5,8,0,9,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332533 : Forces 13 101 13 [2,1,12,0,5,8,0,9,7,11,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332534 : Forces 13 101 13 [2,1,0,12,5,8,0,9,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step332535 : Forces 13 101 13 [2,1,0,0,5,8,12,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step237061 : Forces 13 101 12 [2,1,0,0,5,8,0,9,7,11,6,4] [] Required := by
  refine splitGap ?_ step332532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332533⟩, step332534⟩, True.intro⟩, True.intro⟩, step332535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155159 : Forces 13 101 11 [2,1,0,0,5,8,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step237057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237058⟩, step237059⟩, True.intro⟩, True.intro⟩, step237060⟩, True.intro⟩, True.intro⟩, step237061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91797 : Forces 13 101 10 [2,1,0,0,5,8,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155159
  decide +kernel

theorem step91798 : Forces 13 101 10 [2,1,0,0,5,8,0,0,7,9,6,4] [] Required := by
  refine priced 10003 [(417,p 0x65524e610728f34618830c2),(833,p 0x5511ce60e728d1c318818c2),(417,p 0x4d11ce60e728d1c318818c2),(416,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step44531 : Forces 13 101 9 [2,1,0,0,5,8,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step91793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91794⟩, step91795⟩, True.intro⟩, True.intro⟩, step91796⟩, step91797⟩, True.intro⟩, step91798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91799 : Forces 13 101 10 [2,1,0,0,5,0,8,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91800 : Forces 13 101 10 [2,1,9,0,5,0,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237062 : Forces 13 101 12 [2,1,0,9,5,0,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237063 : Forces 13 101 12 [2,1,11,9,5,0,8,0,7,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step332536 : Forces 13 101 13 [2,1,0,9,5,11,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332537 : Forces 13 101 13 [2,1,12,9,5,11,8,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step332538 : Forces 13 101 13 [2,1,0,9,5,11,8,12,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step332539 : Forces 13 101 13 [2,1,0,9,5,11,8,0,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step237064 : Forces 13 101 12 [2,1,0,9,5,11,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332538⟩, True.intro⟩, step332539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237065 : Forces 13 101 12 [2,1,0,9,5,0,8,11,7,0,6,4] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step332540 : Forces 13 101 13 [2,1,0,9,5,0,8,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332541 : Forces 13 101 13 [2,1,12,9,5,0,8,0,7,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step332542 : Forces 13 101 13 [2,1,0,9,5,12,8,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step332543 : Forces 13 101 13 [2,1,0,9,5,0,8,12,7,11,6,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step237066 : Forces 13 101 12 [2,1,0,9,5,0,8,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step332540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332541⟩, True.intro⟩, True.intro⟩, step332542⟩, True.intro⟩, step332543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155160 : Forces 13 101 11 [2,1,0,9,5,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237063⟩, True.intro⟩, True.intro⟩, step237064⟩, True.intro⟩, step237065⟩, True.intro⟩, step237066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91801 : Forces 13 101 10 [2,1,0,9,5,0,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155160
  decide +kernel

theorem step237067 : Forces 13 101 12 [2,1,0,0,5,9,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237068 : Forces 13 101 12 [2,1,11,0,5,9,8,0,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step332544 : Forces 13 101 13 [2,1,0,11,5,9,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332545 : Forces 13 101 13 [2,1,12,11,5,9,8,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step332546 : Forces 13 101 13 [2,1,0,11,5,9,8,12,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332547 : Forces 13 101 13 [2,1,0,11,5,9,8,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237069 : Forces 13 101 12 [2,1,0,11,5,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332546⟩, True.intro⟩, step332547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332548 : Forces 13 101 13 [2,1,0,0,5,9,8,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332549 : Forces 13 101 13 [2,1,12,0,5,9,8,11,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step332550 : Forces 13 101 13 [2,1,0,12,5,9,8,11,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332551 : Forces 13 101 13 [2,1,0,0,5,9,8,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237070 : Forces 13 101 12 [2,1,0,0,5,9,8,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step332548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332549⟩, step332550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237071 : Forces 13 101 12 [2,1,0,0,5,9,8,0,7,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155161 : Forces 13 101 11 [2,1,0,0,5,9,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237068⟩, step237069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237070⟩, True.intro⟩, step237071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91802 : Forces 13 101 10 [2,1,0,0,5,9,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155161
  decide +kernel

theorem step237072 : Forces 13 101 12 [2,1,0,0,5,0,8,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395744 : Forces 13 101 14 [2,1,11,0,5,0,8,9,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395745 : Forces 13 101 14 [2,1,11,13,5,0,8,9,7,0,6,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step443201 : Forces 13 101 16 [2,1,11,0,5,13,8,9,7,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443202 : Forces 13 101 16 [2,1,11,15,5,13,8,9,7,0,6,4] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step443203 : Forces 13 101 16 [2,1,11,0,5,13,8,9,7,15,6,4] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step428986 : Forces 13 101 15 [2,1,11,0,5,13,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step443201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395746 : Forces 13 101 14 [2,1,11,0,5,13,8,9,7,0,6,4] [] Required := by
  refine advance 0 3 ?_ step428986
  decide +kernel

theorem step395747 : Forces 13 101 14 [2,1,11,0,5,0,8,9,7,13,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step332552 : Forces 13 101 13 [2,1,11,0,5,0,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step395744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395745⟩, True.intro⟩, step395746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237073 : Forces 13 101 12 [2,1,11,0,5,0,8,9,7,0,6,4] [] Required := by
  refine advance 1 3 ?_ step332552
  decide +kernel

theorem step237074 : Forces 13 101 12 [2,1,0,11,5,0,8,9,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step237075 : Forces 13 101 12 [2,1,0,0,5,11,8,9,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237076 : Forces 13 101 12 [2,1,0,0,5,0,8,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step155162 : Forces 13 101 11 [2,1,0,0,5,0,8,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step237072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237073⟩, step237074⟩, True.intro⟩, step237075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91803 : Forces 13 101 10 [2,1,0,0,5,0,8,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155162
  decide +kernel

theorem step237077 : Forces 13 101 12 [2,1,0,0,5,0,8,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step237078 : Forces 13 101 12 [2,1,11,0,5,0,8,0,7,9,6,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step237079 : Forces 13 101 12 [2,1,0,11,5,0,8,0,7,9,6,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step237080 : Forces 13 101 12 [2,1,0,0,5,11,8,0,7,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step237081 : Forces 13 101 12 [2,1,0,0,5,0,8,11,7,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step155163 : Forces 13 101 11 [2,1,0,0,5,0,8,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step237077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237078⟩, step237079⟩, True.intro⟩, step237080⟩, True.intro⟩, step237081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91804 : Forces 13 101 10 [2,1,0,0,5,0,8,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155163
  decide +kernel

theorem step44532 : Forces 13 101 9 [2,1,0,0,5,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step91799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91800⟩, step91801⟩, True.intro⟩, step91802⟩, True.intro⟩, step91803⟩, True.intro⟩, step91804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91805 : Forces 13 101 10 [2,1,0,0,5,0,0,8,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step91806 : Forces 13 101 10 [2,1,9,0,5,0,0,8,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91807 : Forces 13 101 10 [2,1,0,9,5,0,0,8,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step237082 : Forces 13 101 12 [2,1,0,0,5,9,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237083 : Forces 13 101 12 [2,1,11,0,5,9,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step237084 : Forces 13 101 12 [2,1,0,11,5,9,0,8,7,0,6,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237085 : Forces 13 101 12 [2,1,0,0,5,9,11,8,7,0,6,4] [] Required := by
  refine priced 10003 [(370,p 0x326292314814a38f34618828c2),(618,p 0x326292314814a38d2c518828c2),(123,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step237086 : Forces 13 101 12 [2,1,0,0,5,9,0,8,7,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step155164 : Forces 13 101 11 [2,1,0,0,5,9,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step237082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237083⟩, step237084⟩, True.intro⟩, True.intro⟩, step237085⟩, True.intro⟩, True.intro⟩, step237086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91808 : Forces 13 101 10 [2,1,0,0,5,9,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155164
  decide +kernel

theorem step91809 : Forces 13 101 10 [2,1,0,0,5,0,9,8,7,0,6,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40a51c992628f34618828c2),(3,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step91810 : Forces 13 101 10 [2,1,0,0,5,0,0,8,7,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44533 : Forces 13 101 9 [2,1,0,0,5,0,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step91805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91806⟩, step91807⟩, True.intro⟩, step91808⟩, step91809⟩, True.intro⟩, True.intro⟩, step91810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44534 : Forces 13 101 9 [2,1,0,0,5,0,0,0,7,8,6,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19790 : Forces 13 101 8 [2,1,0,0,5,0,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step44528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44529⟩, step44530⟩, True.intro⟩, step44531⟩, step44532⟩, step44533⟩, True.intro⟩, step44534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44535 : Forces 13 101 9 [2,1,0,0,5,0,0,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step44536 : Forces 13 101 9 [2,1,8,0,5,0,0,0,0,7,6,4] [] Required := by
  refine priced 9999 [(714,p 0x195513c731468a41852082902),(715,p 0x154d13c63142908),(1428,p 0x1544f3463142108),(714,p 0x1344f3463142108)] ?_
  decide +kernel

theorem step44537 : Forces 13 101 9 [2,1,0,8,5,0,0,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step44538 : Forces 13 101 9 [2,1,0,0,5,8,0,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step91811 : Forces 13 101 10 [2,1,0,0,5,0,8,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91812 : Forces 13 101 10 [2,1,9,0,5,0,8,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237087 : Forces 13 101 12 [2,1,0,9,5,0,8,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step237088 : Forces 13 101 12 [2,1,11,9,5,0,8,0,0,7,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step332553 : Forces 13 101 13 [2,1,0,9,5,11,8,0,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step332554 : Forces 13 101 13 [2,1,12,9,5,11,8,0,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443204 : Forces 13 101 16 [2,1,0,9,5,11,8,12,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443205 : Forces 13 101 16 [2,1,15,9,5,11,8,12,0,7,6,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step450857 : Forces 13 101 19 [2,1,0,9,5,11,8,12,15,7,6,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450858 : Forces 13 101 19 [2,1,18,9,5,11,8,12,15,7,6,4] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step450440 : Forces 13 101 18 [2,1,0,9,5,11,8,12,15,7,6,4] [] Required := by
  refine splitGap ?_ step450857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448907 : Forces 13 101 17 [2,1,0,9,5,11,8,12,15,7,6,4] [] Required := by
  refine advance 9 12 ?_ step450440
  decide +kernel

theorem step443206 : Forces 13 101 16 [2,1,0,9,5,11,8,12,15,7,6,4] [] Required := by
  refine advance 4 6 ?_ step448907
  decide +kernel

theorem step428987 : Forces 13 101 15 [2,1,0,9,5,11,8,12,0,7,6,4] [] Required := by
  refine splitGap ?_ step443204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395748 : Forces 13 101 14 [2,1,0,9,5,11,8,12,0,7,6,4] [] Required := by
  refine advance 3 5 ?_ step428987
  decide +kernel

theorem step332555 : Forces 13 101 13 [2,1,0,9,5,11,8,12,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395748
  decide +kernel

theorem step332556 : Forces 13 101 13 [2,1,0,9,5,11,8,0,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step237089 : Forces 13 101 12 [2,1,0,9,5,11,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step332553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332555⟩, step332556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332557 : Forces 13 101 13 [2,1,0,9,5,0,8,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332558 : Forces 13 101 13 [2,1,12,9,5,0,8,11,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332559 : Forces 13 101 13 [2,1,0,9,5,12,8,11,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332560 : Forces 13 101 13 [2,1,0,9,5,0,8,11,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step237090 : Forces 13 101 12 [2,1,0,9,5,0,8,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step332557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332558⟩, True.intro⟩, True.intro⟩, step332559⟩, True.intro⟩, True.intro⟩, step332560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332561 : Forces 13 101 13 [2,1,0,9,5,0,8,0,11,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332562 : Forces 13 101 13 [2,1,12,9,5,0,8,0,11,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332563 : Forces 13 101 13 [2,1,0,9,5,12,8,0,11,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332564 : Forces 13 101 13 [2,1,0,9,5,0,8,12,11,7,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step237091 : Forces 13 101 12 [2,1,0,9,5,0,8,0,11,7,6,4] [] Required := by
  refine splitGap ?_ step332561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332562⟩, True.intro⟩, True.intro⟩, step332563⟩, True.intro⟩, step332564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155165 : Forces 13 101 11 [2,1,0,9,5,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step237087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237088⟩, True.intro⟩, True.intro⟩, step237089⟩, True.intro⟩, step237090⟩, step237091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91813 : Forces 13 101 10 [2,1,0,9,5,0,8,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155165
  decide +kernel

theorem step91814 : Forces 13 101 10 [2,1,0,0,5,9,8,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step91815 : Forces 13 101 10 [2,1,0,0,5,0,8,9,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91816 : Forces 13 101 10 [2,1,0,0,5,0,8,0,9,7,6,4] [] Required := by
  refine priced 10002 [(370,p 0x64a41c890628f2c518828c2),(371,p 0x5ca41c88e628f2c518828c2),(1111,p 0x4c841c78e628b1c318818c2),(370,p 0x2108)] ?_
  decide +kernel

theorem step44539 : Forces 13 101 9 [2,1,0,0,5,0,8,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step91811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91812⟩, step91813⟩, True.intro⟩, step91814⟩, True.intro⟩, step91815⟩, step91816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91817 : Forces 13 101 10 [2,1,0,0,5,0,0,8,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step91818 : Forces 13 101 10 [2,1,9,0,5,0,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step91819 : Forces 13 101 10 [2,1,0,9,5,0,0,8,0,7,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step237092 : Forces 13 101 12 [2,1,0,0,5,9,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237093 : Forces 13 101 12 [2,1,11,0,5,9,0,8,0,7,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step332565 : Forces 13 101 13 [2,1,0,11,5,9,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332566 : Forces 13 101 13 [2,1,12,11,5,9,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443207 : Forces 13 101 16 [2,1,0,11,5,9,12,8,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443208 : Forces 13 101 16 [2,1,15,11,5,9,12,8,0,7,6,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step450859 : Forces 13 101 19 [2,1,0,11,5,9,12,8,15,7,6,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450860 : Forces 13 101 19 [2,1,18,11,5,9,12,8,15,7,6,4] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step450441 : Forces 13 101 18 [2,1,0,11,5,9,12,8,15,7,6,4] [] Required := by
  refine splitGap ?_ step450859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448908 : Forces 13 101 17 [2,1,0,11,5,9,12,8,15,7,6,4] [] Required := by
  refine advance 9 12 ?_ step450441
  decide +kernel

theorem step443209 : Forces 13 101 16 [2,1,0,11,5,9,12,8,15,7,6,4] [] Required := by
  refine advance 3 5 ?_ step448908
  decide +kernel

theorem step428988 : Forces 13 101 15 [2,1,0,11,5,9,12,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step443207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395749 : Forces 13 101 14 [2,1,0,11,5,9,12,8,0,7,6,4] [] Required := by
  refine advance 4 6 ?_ step428988
  decide +kernel

theorem step332567 : Forces 13 101 13 [2,1,0,11,5,9,12,8,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395749
  decide +kernel

theorem step332568 : Forces 13 101 13 [2,1,0,11,5,9,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step237094 : Forces 13 101 12 [2,1,0,11,5,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step332565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332567⟩, True.intro⟩, step332568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332569 : Forces 13 101 13 [2,1,0,0,5,9,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step332570 : Forces 13 101 13 [2,1,12,0,5,9,11,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332571 : Forces 13 101 13 [2,1,0,12,5,9,11,8,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step332572 : Forces 13 101 13 [2,1,0,0,5,9,11,8,12,7,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step237095 : Forces 13 101 12 [2,1,0,0,5,9,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step332569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332570⟩, step332571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332573 : Forces 13 101 13 [2,1,0,0,5,9,0,8,11,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332574 : Forces 13 101 13 [2,1,12,0,5,9,0,8,11,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332575 : Forces 13 101 13 [2,1,0,12,5,9,0,8,11,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step332576 : Forces 13 101 13 [2,1,0,0,5,9,12,8,11,7,6,4] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step237096 : Forces 13 101 12 [2,1,0,0,5,9,0,8,11,7,6,4] [] Required := by
  refine splitGap ?_ step332573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332574⟩, step332575⟩, True.intro⟩, True.intro⟩, step332576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155166 : Forces 13 101 11 [2,1,0,0,5,9,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step237092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237093⟩, step237094⟩, True.intro⟩, True.intro⟩, step237095⟩, True.intro⟩, step237096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91820 : Forces 13 101 10 [2,1,0,0,5,9,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155166
  decide +kernel

theorem step91821 : Forces 13 101 10 [2,1,0,0,5,0,9,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step91822 : Forces 13 101 10 [2,1,0,0,5,0,0,8,9,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step44540 : Forces 13 101 9 [2,1,0,0,5,0,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step91817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91818⟩, step91819⟩, True.intro⟩, step91820⟩, step91821⟩, True.intro⟩, step91822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44541 : Forces 13 101 9 [2,1,0,0,5,0,0,0,8,7,6,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19791 : Forces 13 101 8 [2,1,0,0,5,0,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step44535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44536⟩, step44537⟩, True.intro⟩, step44538⟩, step44539⟩, step44540⟩, step44541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8993 : Forces 13 101 7 [2,1,0,0,0,5,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step8994 : Forces 13 101 7 [2,1,6,0,0,5,0,0,0,0,0,4] [] Required := by
  refine priced 10004 [(64,p 0x1965965728e62678c41862083102),(65,p 0x1965965524e62268c41862083102),(43,p 0x196595d324e62268c41862083102),(558,p 0x1965955324e61e68a41852082102),(236,p 0x196574d120e61e58841842082102),(558,p 0x196554d120e61a48841842082102),(922,p 0x1955344739c314a)] ?_
  decide +kernel

end Pure13L101
