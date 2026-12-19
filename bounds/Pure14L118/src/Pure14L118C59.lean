import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12788 : Forces 14 118 10 [1,5,0,0,0,0,0,0,2,0,8,4,3] [9] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step12789 : Forces 14 118 10 [1,5,9,0,0,0,0,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step12790 : Forces 14 118 10 [1,5,0,9,0,0,0,0,2,0,8,4,3] [] Required := by
  refine priced 10005 [(152,p 0x6cd524caa9a6394834518828c2),(606,p 0x6cd524aa699e39482c518828c2),(303,p 0x6cd524aa699e31482c418820c2),(909,p 0x4cf34529418c6),(454,p 0x1e318c)] ?_
  decide +kernel

theorem step24022 : Forces 14 118 11 [1,5,0,0,9,0,0,0,2,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step24023 : Forces 14 118 11 [1,5,10,0,9,0,0,0,2,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step24024 : Forces 14 118 11 [1,5,0,10,9,0,0,0,2,0,8,4,3] [] Required := by
  refine priced 10000 [(333,p 0x366a926554c9314398834518828c2),(667,p 0x366a925534c731431882c518828c2),(667,p 0x133c631818c6)] ?_
  decide +kernel

theorem step24025 : Forces 14 118 11 [1,5,0,0,9,10,0,0,2,0,8,4,3] [] Required := by
  refine priced 9997 [(256,p 0x366a926d524e612728f34518828c2),(513,p 0x366a925d324e612728f34518828c2),(769,p 0x1529492678e730b1c318818c2)] ?_
  decide +kernel

theorem step44858 : Forces 14 118 12 [1,5,0,0,9,0,10,0,2,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44859 : Forces 14 118 12 [1,5,11,0,9,0,10,0,2,0,8,4,3] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c731468a41852082902),(2,p 0x294a1284073182108)] ?_
  decide +kernel

theorem step44860 : Forces 14 118 12 [1,5,0,11,9,0,10,0,2,0,8,4,3] [] Required := by
  refine priced 33 [(2,p 0x1b35492e520e4c9314398834518828c2),(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step131166 : Forces 14 118 14 [1,5,0,0,9,11,10,0,2,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step131167 : Forces 14 118 14 [1,5,13,0,9,11,10,0,2,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0xa94a4894202908)] ?_
  decide +kernel

theorem step131168 : Forces 14 118 14 [1,5,0,13,9,11,10,0,2,0,8,4,3] [] Required := by
  refine priced 9997 [(345,p 0x6cd524b9483894184a0a34518828c2),(689,p 0x6cd524a928389418420a2c518828c2),(345,p 0x942018c6)] ?_
  decide +kernel

theorem step131169 : Forces 14 118 14 [1,5,0,0,9,11,10,13,2,0,8,4,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step131170 : Forces 14 118 14 [1,5,0,0,9,11,10,0,2,13,8,4,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step83520 : Forces 14 118 13 [1,5,0,0,9,11,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step131166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131167⟩, step131168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131169⟩, True.intro⟩, step131170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44861 : Forces 14 118 12 [1,5,0,0,9,11,10,0,2,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83520
  decide +kernel

theorem step44862 : Forces 14 118 12 [1,5,0,0,9,0,10,11,2,0,8,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44863 : Forces 14 118 12 [1,5,0,0,9,0,10,0,2,11,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24026 : Forces 14 118 11 [1,5,0,0,9,0,10,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step44858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44859⟩, step44860⟩, True.intro⟩, step44861⟩, True.intro⟩, step44862⟩, True.intro⟩, step44863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24027 : Forces 14 118 11 [1,5,0,0,9,0,0,10,2,0,8,4,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step24028 : Forces 14 118 11 [1,5,0,0,9,0,0,0,2,10,8,4,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step12791 : Forces 14 118 10 [1,5,0,0,9,0,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step24022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24023⟩, step24024⟩, True.intro⟩, step24025⟩, step24026⟩, step24027⟩, True.intro⟩, step24028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24029 : Forces 14 118 11 [1,5,0,0,0,9,0,0,2,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step24030 : Forces 14 118 11 [1,5,10,0,0,9,0,0,2,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step24031 : Forces 14 118 11 [1,5,0,10,0,9,0,0,2,0,8,4,3] [] Required := by
  refine priced 9999 [(370,p 0x366a9255324e61e394834518828c2),(741,p 0x366a9255324e61e31482c418820c2),(1111,p 0x98e738529418c6)] ?_
  decide +kernel

theorem step44864 : Forces 14 118 12 [1,5,0,0,10,9,0,0,2,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step44865 : Forces 14 118 12 [1,5,11,0,10,9,0,0,2,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0xa94a4933c73982108)] ?_
  decide +kernel

theorem step44866 : Forces 14 118 12 [1,5,0,11,10,9,0,0,2,0,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730939439c834518828c2)] ?_
  decide +kernel

theorem step131171 : Forces 14 118 14 [1,5,0,0,10,9,11,0,2,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step131172 : Forces 14 118 14 [1,5,13,0,10,9,11,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step159790 : Forces 14 118 15 [1,5,0,13,10,9,11,0,2,0,8,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159791 : Forces 14 118 15 [1,5,14,13,10,9,11,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step159792 : Forces 14 118 15 [1,5,0,13,10,9,11,14,2,0,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x6cd52452902c418820c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step159793 : Forces 14 118 15 [1,5,0,13,10,9,11,0,2,14,8,4,3] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step131173 : Forces 14 118 14 [1,5,0,13,10,9,11,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step159790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159792⟩, True.intro⟩, step159793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131174 : Forces 14 118 14 [1,5,0,0,10,9,11,13,2,0,8,4,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step131175 : Forces 14 118 14 [1,5,0,0,10,9,11,0,2,13,8,4,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step83521 : Forces 14 118 13 [1,5,0,0,10,9,11,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step131171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131172⟩, step131173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131174⟩, True.intro⟩, step131175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44867 : Forces 14 118 12 [1,5,0,0,10,9,11,0,2,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83521
  decide +kernel

theorem step44868 : Forces 14 118 12 [1,5,0,0,10,9,0,11,2,0,8,4,3] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34618830c2),(370,p 0xa52878e73091c318818c2),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step44869 : Forces 14 118 12 [1,5,0,0,10,9,0,0,2,11,8,4,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step24032 : Forces 14 118 11 [1,5,0,0,10,9,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step44864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44865⟩, step44866⟩, True.intro⟩, True.intro⟩, step44867⟩, step44868⟩, True.intro⟩, step44869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24033 : Forces 14 118 11 [1,5,0,0,0,9,10,0,2,0,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c3cd2c418820c2),(2,p 0x842059218c6)] ?_
  decide +kernel

theorem step24034 : Forces 14 118 11 [1,5,0,0,0,9,0,10,2,0,8,4,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step24035 : Forces 14 118 11 [1,5,0,0,0,9,0,0,2,10,8,4,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step12792 : Forces 14 118 10 [1,5,0,0,0,9,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step24029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24030⟩, step24031⟩, step24032⟩, True.intro⟩, step24033⟩, step24034⟩, True.intro⟩, step24035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24036 : Forces 14 118 11 [1,5,0,0,0,0,9,0,2,0,8,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step24037 : Forces 14 118 11 [1,5,10,0,0,0,9,0,2,0,8,4,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step24038 : Forces 14 118 11 [1,5,0,10,0,0,9,0,2,0,8,4,3] [] Required := by
  refine priced 10005 [(152,p 0x366a9264a41c9a6394834518828c2),(606,p 0x366a9254941c99e39482c518828c2),(303,p 0x366a9254941c99e31482c418820c2),(909,p 0x4a1034529418c6)] ?_
  decide +kernel

theorem step44870 : Forces 14 118 12 [1,5,0,0,10,0,9,0,2,0,8,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step44871 : Forces 14 118 12 [1,5,11,0,10,0,9,0,2,0,8,4,3] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e4c731468a41852082902),(2,p 0x294a1284073182108)] ?_
  decide +kernel

theorem step44872 : Forces 14 118 12 [1,5,0,11,10,0,9,0,2,0,8,4,3] [] Required := by
  refine priced 33 [(2,p 0x1b35492e520e4c9314398834518828c2),(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step131176 : Forces 14 118 14 [1,5,0,0,10,11,9,0,2,0,8,4,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step159794 : Forces 14 118 15 [1,5,13,0,10,11,9,0,2,0,8,4,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step180455 : Forces 14 118 17 [1,5,13,14,10,11,9,0,2,0,8,4,3] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step180456 : Forces 14 118 17 [1,5,13,14,10,11,9,16,2,0,8,4,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step180457 : Forces 14 118 17 [1,5,13,14,10,11,9,0,2,16,8,4,3] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step173322 : Forces 14 118 16 [1,5,13,14,10,11,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step180455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180456⟩, True.intro⟩, step180457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159795 : Forces 14 118 15 [1,5,13,14,10,11,9,0,2,0,8,4,3] [] Required := by
  refine advance 10 13 ?_ step173322
  decide +kernel

theorem step159796 : Forces 14 118 15 [1,5,13,0,10,11,9,14,2,0,8,4,3] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step159797 : Forces 14 118 15 [1,5,13,0,10,11,9,0,2,14,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step131177 : Forces 14 118 14 [1,5,13,0,10,11,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step159794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159796⟩, True.intro⟩, step159797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159798 : Forces 14 118 15 [1,5,0,13,10,11,9,0,2,0,8,4,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159799 : Forces 14 118 15 [1,5,14,13,10,11,9,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step159800 : Forces 14 118 15 [1,5,0,13,10,11,9,14,2,0,8,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step159801 : Forces 14 118 15 [1,5,0,13,10,11,9,0,2,14,8,4,3] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step131178 : Forces 14 118 14 [1,5,0,13,10,11,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step159798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159800⟩, True.intro⟩, step159801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131179 : Forces 14 118 14 [1,5,0,0,10,11,9,13,2,0,8,4,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step131180 : Forces 14 118 14 [1,5,0,0,10,11,9,0,2,13,8,4,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step83522 : Forces 14 118 13 [1,5,0,0,10,11,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step131176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131177⟩, step131178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131179⟩, True.intro⟩, step131180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44873 : Forces 14 118 12 [1,5,0,0,10,11,9,0,2,0,8,4,3] [] Required := by
  refine advance 10 12 ?_ step83522
  decide +kernel

theorem step44874 : Forces 14 118 12 [1,5,0,0,10,0,9,11,2,0,8,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44875 : Forces 14 118 12 [1,5,0,0,10,0,9,0,2,11,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24039 : Forces 14 118 11 [1,5,0,0,10,0,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step44870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44871⟩, step44872⟩, True.intro⟩, step44873⟩, True.intro⟩, step44874⟩, True.intro⟩, step44875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24040 : Forces 14 118 11 [1,5,0,0,0,10,9,0,2,0,8,4,3] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c3cd2c418820c2),(2,p 0x842059218c6)] ?_
  decide +kernel

theorem step24041 : Forces 14 118 11 [1,5,0,0,0,0,9,10,2,0,8,4,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step24042 : Forces 14 118 11 [1,5,0,0,0,0,9,0,2,10,8,4,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step12793 : Forces 14 118 10 [1,5,0,0,0,0,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step24036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24037⟩, step24038⟩, step24039⟩, step24040⟩, True.intro⟩, step24041⟩, True.intro⟩, step24042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12794 : Forces 14 118 10 [1,5,0,0,0,0,0,9,2,0,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x6cd5245a904d334b24418820c2),(4,p 0x79a59218c6)] ?_
  decide +kernel

theorem step12795 : Forces 14 118 10 [1,5,0,0,0,0,0,0,2,9,8,4,3] [] Required := by
  refine priced 58 [(4,p 0x1755344f34518828c2),(2,p 0x154d13cd24418820c2),(2,p 0x1344f3491c318818c2)] ?_
  decide +kernel

theorem step6076 : Forces 14 118 9 [1,5,0,0,0,0,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step12788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12789⟩, step12790⟩, step12791⟩, step12792⟩, step12793⟩, step12794⟩, True.intro⟩, step12795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step557 : Forces 14 118 6 [1,0,5,0,0,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa49555344d1883162882),(834,p 0x36a94a49344f34910830e1882)] ?_
  decide +kernel

theorem step558 : Forces 14 118 6 [1,0,0,5,0,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(136,p 0x36d9aa49b5d54c929069a3082),(477,p 0x36d9aa4975534472906962882),(85,p 0x36d9aa4954d33c72905922082),(86,p 0x36d9aa4934d33c72905922082),(85,p 0x36d9aa4934d33c62905922082),(289,p 0x36a94a4934cf3452904922082),(69,p 0x18b5933c631838a1082),(153,p 0x5ad618c60a1082),(554,p 0xa1082)] ?_
  decide +kernel

theorem step559 : Forces 14 118 6 [1,0,0,0,5,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(909,p 0x36d9aa49755324c51e6962882),(909,p 0xb5ac38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step1350 : Forces 14 118 7 [1,0,0,0,0,5,0,0,2,0,0,4,3] [6] Required := by
  refine priced 58 [(4,p 0x36d9aa49754939889e6962882),(2,p 0x36d94a4954c839879a4922082),(2,p 0xd94a51344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1351 : Forces 14 118 7 [1,6,0,0,0,5,0,0,2,0,0,4,3] [] Required := by
  refine collision 0 2 11 13 7 ?_
  decide +kernel

theorem step1352 : Forces 14 118 7 [1,0,6,0,0,5,0,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(179,p 0x1b6cd524dae51cc4cf1c831a3082),(267,p 0x1b6cd524baa51cc4cf1c831a3082),(143,p 0x1b6cd524aa649cc3cd1883122082),(72,p 0x1b6cb524aa649cc3cb1083122082),(18,p 0x1b5cb524aa649cc3c91083122082),(89,p 0x1b5cb524aa649cc3491083122082),(18,p 0x1b54a5249a649cc3491083122082),(875,p 0x1b54a52499e39cc34910830e1882)] ?_
  decide +kernel

theorem step1353 : Forces 14 118 7 [1,0,0,6,0,5,0,0,2,0,0,4,3] [] Required := by
  refine priced 10003 [(132,p 0x1b6cd524daa51cc4c929079a3082),(263,p 0x1b6cd524baa49cc4472906962882),(362,p 0x1b6cd524ba649cc3c72906922082),(65,p 0x1b6cc5249a649cc3c72904922082),(395,p 0x1b5ca5249a641cc3462904922082),(66,p 0x2d6b0a1082),(756,p 0xa1082)] ?_
  decide +kernel

theorem step1354 : Forces 14 118 7 [1,0,0,0,6,5,0,0,2,0,0,4,3] [] Required := by
  refine priced 10001 [(811,p 0x1b6cd524baa49cc24e51e6962882),(90,p 0x1b6cd524aa641cc1ce51a5962882),(270,p 0xd94a5131ce71238e1882),(270,p 0x16b58739c38a1082),(586,p 0xa1082)] ?_
  decide +kernel

theorem step1355 : Forces 14 118 7 [1,0,0,0,0,5,6,0,2,0,0,4,3] [] Required := by
  refine priced 9999 [(201,p 0x1b6cd524b94838a41899e79a3082),(336,p 0x1b6cd524a94838941899e6922082),(671,p 0x1b6cb524992838941879a4922082),(67,p 0xdaa52924c841c69248e1882),(67,p 0xb94a50629438e1882),(638,p 0xa1082)] ?_
  decide +kernel

theorem step1356 : Forces 14 118 7 [1,0,0,0,0,5,0,6,2,0,0,4,3] [] Required := by
  refine priced 9999 [(156,p 0x1b6cd5246a9054a3989a269a3082),(365,p 0x1b6cd5246a905493989a26962882),(156,p 0x1b6cd5246a9054939899a6962882),(208,p 0x1b54a52452904c83986964922082),(157,p 0x36529444739869248e1882),(104,p 0xd94a50839c59248e1882),(156,p 0xd94a50839c59238e1882),(156,p 0x1238a1082),(521,p 0xa1082)] ?_
  decide +kernel

theorem step1357 : Forces 14 118 7 [1,0,0,0,0,5,0,0,2,6,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49754939889e6962882),(2,p 0xd9ab5154c839879a4922082),(2,p 0x1ab59344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1358 : Forces 14 118 7 [1,0,0,0,0,5,0,0,2,0,6,4,3] [] Required := by
  refine priced 10001 [(111,p 0xd9aa49954939889e6962882),(167,p 0xd9aa49754939889e6962882),(111,p 0xd9aa4974c939879a5922082),(500,p 0xd9aa4934c939879a5922082),(111,p 0xd9aa4934c939869a4922082),(278,p 0xb94a4934c739869648e1882),(278,p 0x4c739c69238a1082),(888,p 0x44739c59238a1082)] ?_
  decide +kernel

theorem step560 : Forces 14 118 6 [1,0,0,0,0,5,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step1350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1351⟩, step1352⟩, step1353⟩, step1354⟩, True.intro⟩, step1355⟩, step1356⟩, True.intro⟩, step1357⟩, step1358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step561 : Forces 14 118 6 [1,0,0,0,0,0,5,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa49529072699e6962882),(476,p 0x36d9aa49525072679a5922082),(477,p 0x36a94a49325071e69648e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step562 : Forces 14 118 6 [1,0,0,0,0,0,0,5,2,0,0,4,3] [] Required := by
  refine collision 7 9 11 13 7 ?_
  decide +kernel

theorem step563 : Forces 14 118 6 [1,0,0,0,0,0,0,0,2,5,0,4,3] [] Required := by
  refine collision 8 10 11 13 7 ?_
  decide +kernel

theorem step564 : Forces 14 118 6 [1,0,0,0,0,0,0,0,2,0,5,4,3] [] Required := by
  refine priced 9999 [(269,p 0x1b35492eaa699e6962882),(61,p 0x1b35492e9a699e6962882),(268,p 0x1b35492e9a689e6962882),(336,p 0x1b35492a9a679a5922082),(12,p 0x172d49269a67964922082),(110,p 0x172d492699e6964922082),(238,p 0x294a2689e69238e1882),(220,p 0x2679a59238a1082),(208,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step108 : Forces 14 118 4 [1,0,0,0,0,0,0,0,0,2,0,0,0] [3] Required := by
  refine priced 58 [(4,p 0x6db6cd5a8daeaa689e6962882),(2,p 0x6db6cd5a8aaa9a279a4922082),(2,p 0x1b6cd5ac9a689e69238e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step109 : Forces 14 118 4 [1,3,0,0,0,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10003 [(36,p 0x36db66ad46db6d55513c618830c2),(572,p 0x36db66ad46d755344f34518828c2),(15,p 0x36db66ad46d555144d24418820c2),(483,p 0x36db66ad45554d13cd24418820c2),(16,p 0x36db66ad45554d13cb24418820c2),(102,p 0x36db66ad455344f3c91c318818c2),(44,p 0x6cd6309a289a314a1c318818c2),(23,p 0x6cd6309a279a314a1c318818c2),(22,p 0xd9ac61321081a314a1c318818c2),(45,p 0xd9ac608420294a1c318818c2),(23,p 0x6cc63018c6),(4119,p 0x6b5a)] ?_
  decide +kernel

theorem step110 : Forces 14 118 4 [1,0,3,0,0,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(30,p 0x36db66ad46db5554cf1c831a3082),(31,p 0x36db66ad46d75554cf1c831a3082),(427,p 0x36db66ad46d555344d1883162882),(183,p 0x36db66ad46554d344d1883162882),(183,p 0x36db66ad45554d144b1483122082),(122,p 0x36db66ad45554d13cb1483122082),(365,p 0x36db65ad455344f34910830e1882),(244,p 0xdb66ad655344f34910830e1882),(61,p 0x366b184d13cd14a50e1882),(366,p 0x366318)] ?_
  decide +kernel

theorem step111 : Forces 14 118 4 [1,0,0,3,0,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0x36db66ad46db5534c929079a3082),(651,p 0x36db66ad46d75534472906962882),(10,p 0x36db66ad46d54d33c72905922082),(19,p 0x36db66ad45554d33c62904922082),(340,p 0x36db66ad45554d13c62904922082),(9,p 0x36db66ad45534d13c62904922082),(142,p 0x36db65ad44d34d13462904922082),(19,p 0xdb66ad64d34d12c52904922082),(113,p 0x36d9ab59344f18c60a1082),(571,p 0x1b358c0a1082),(3107,p 0x6b5a)] ?_
  decide +kernel

theorem step112 : Forces 14 118 4 [1,0,0,0,3,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10000 [(135,p 0x36db66ad46d955324c51e69a2882),(541,p 0x36db66ad46d755320c51e6962882),(157,p 0x36db66ad45d54d120c51a5962882),(45,p 0x36db66ad45554d120c51658e1882),(90,p 0x36db66ad45534d120c51658e1882),(91,p 0x36db662d455344f1cc51638e1882),(45,p 0xdb66ad64d344f18c51638e1882),(157,p 0xdb66ad64d344f18c51238e1882),(45,p 0xdb66ad64d344d18c51238e1882),(1262,p 0x6cc6301084),(45,p 0xd6b41084),(3108,p 0x6b5a)] ?_
  decide +kernel

theorem step113 : Forces 14 118 4 [1,0,0,0,0,3,0,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(113,p 0x36db66ad46db54a398a9e69a3082),(440,p 0x36db66ad46d754939889e6962882),(11,p 0x36db66ad45554c839889a4922082),(599,p 0x36db66ad45554c839879a4922082),(11,p 0x36db66ad455544839879648e1882),(130,p 0x6db64c5a8aa278e730629438e1882),(50,p 0x1b358c10840629438e1882),(463,p 0x1b358c0a1082)] ?_
  decide +kernel

theorem step114 : Forces 14 118 4 [1,0,0,0,0,0,3,0,0,2,0,0,0] [] Required := by
  refine priced 10001 [(575,p 0x36db66ad46d529072699e5962882),(230,p 0x36db66ad45d525072279a5922082),(344,p 0x36db66ad45532507227964922082),(115,p 0x36db66ad45532507227964921882),(115,p 0x36db65ad45532507227964921882),(403,p 0x1b358c0a1082),(3218,p 0x6b5a)] ?_
  decide +kernel

theorem step115 : Forces 14 118 4 [1,0,0,0,0,0,0,3,0,2,0,0,0] [] Required := by
  refine priced 10000 [(14,p 0x36db66ad46cd4a0daaaa269a3082),(57,p 0x36db66ad46cd4a0baaaa269a3082),(14,p 0x36db66ad46cd4a0ba689e6962882),(499,p 0x36db66ad46cb4a0aa689e6962882),(14,p 0x36db66ad46cb4a0aa289a5962882),(527,p 0x36db66ad454a4a09a279a4922082),(15,p 0x36db66ad454a4a09a27964922082),(57,p 0x6db6cd5a8a94941134629438e1882),(142,p 0x36d96b59134629438e1882),(513,p 0x1b358c0a1082)] ?_
  decide +kernel

theorem step116 : Forces 14 118 4 [1,0,0,0,0,0,0,0,3,2,0,0,0] [] Required := by
  refine priced 58 [(4,p 0x36db66ad435692eaa689e6962882),(2,p 0x1b6db356a2a9a279a4922082),(2,p 0x6db356b2689e69238e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step117 : Forces 14 118 4 [1,0,0,0,0,0,0,0,0,2,3,0,0] [] Required := by
  refine priced 58 [(4,p 0x36d9ac58d628daeaa689e6962882),(2,p 0x36d9ac58d628aaa9a279a4922082),(2,p 0x1b6cd62c9a689e69238e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step118 : Forces 14 118 4 [1,0,0,0,0,0,0,0,0,2,0,3,0] [] Required := by
  refine priced 10003 [(31,p 0x366b586cd5a8daeaaa89e6962882),(550,p 0x366b586cd5a8daeaa689e6962882),(31,p 0x366b586cd5a8daaaa689a5922082),(137,p 0x366b586cd5a8caa9a279a5922082),(31,p 0x366b586cd5a8caa9a279a4922082),(321,p 0x366b586cd5a8aaa9a279a4922082),(107,p 0x366b586cd5a8aaa8a279648e1882),(31,p 0xd9ad61544f3c529438e1882),(351,p 0x366b5844f34529438a1082),(31,p 0x1b35ac10840631838a1082),(459,p 0x1b35ac0a1082)] ?_
  decide +kernel

theorem step257 : Forces 14 118 5 [1,0,0,0,0,0,0,0,0,2,0,0,3] [4] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8daeaa689e6962882),(2,p 0x1b6cd5a8aaa9a279a4922082),(2,p 0x6cd5ac9a689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step258 : Forces 14 118 5 [1,4,0,0,0,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 80 [(1,p 0xdb66ad46d755544f34618830c2),(3,p 0xdb66ad46d755544f34518828c2),(2,p 0xdb66ad465555144d2c518828c2),(2,p 0xdb66ad45554513cb24418820c2),(2,p 0xdb66ad45554513cb24318818c2),(10,p 0x6318)] ?_
  decide +kernel

theorem step259 : Forces 14 118 5 [1,0,4,0,0,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 10002 [(2,p 0xdb66ad46db6d755120831e3882),(23,p 0xdb66ad46d955544f18831a3082),(119,p 0xdb66ad46d755544f1883162882),(449,p 0xdb66ad46d755344f1883162882),(119,p 0xdb66ad46d755344d1883162882),(426,p 0xdb66ad45554513cb1083122082),(96,p 0x36c96b5154513cd10840e1882),(45,p 0x6b1855144f14a50e1882),(282,p 0x1ac6113cd14a50e1882)] ?_
  decide +kernel

theorem step260 : Forces 14 118 5 [1,0,0,4,0,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46d75534472906962882),(1,p 0xdb66ad45554d13c62904922082),(1,p 0x358c0a1082)] ?_
  decide +kernel

theorem step261 : Forces 14 118 5 [1,0,0,0,4,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 10002 [(691,p 0xdb66ad46d755320c51e6962882),(37,p 0xdb66ad465555120c51a5962882),(132,p 0xdb66ad45d555120c51a5962882),(37,p 0xdb66ad45d555120c5165962882),(46,p 0xdb66ad455545120c51658e1882),(154,p 0xdb66ad455545120c51638e1882),(46,p 0xdb66ad455144f1cc51638e1882),(15,p 0xd96b5954513c731438e1882),(121,p 0x6cb5ac421034631438e1882),(649,p 0x358c0a1082)] ?_
  decide +kernel

theorem step262 : Forces 14 118 5 [1,0,0,0,0,4,0,0,0,2,0,0,3] [] Required := by
  refine priced 9999 [(262,p 0xdb66ad46d954a39899e69a3082),(59,p 0xdb66ad46d754a39889e6962882),(87,p 0xdb66ad46d754939889e6962882),(29,p 0xdb66ad46d754939889e6922082),(29,p 0xdb66ad465554939889e6922082),(30,p 0xdb66ad465554939889a5922082),(175,p 0xdb66ad45d54c839889a4922082),(320,p 0xdb66ad45554c839879a4922082),(175,p 0xdb66ad455544839879a4922082),(233,p 0xdb25ad45513c739869238e1882),(365,p 0x358c0a1082)] ?_
  decide +kernel

theorem step263 : Forces 14 118 5 [1,0,0,0,0,0,4,0,0,2,0,0,3] [] Required := by
  refine priced 10003 [(250,p 0xdb66ad46d729072a89e6962882),(179,p 0xdb66ad465529072a89e5962882),(250,p 0xdb66ad465529072689e5962882),(71,p 0xdb66ad465529072289a5962882),(36,p 0xdb66ad45d525072279a5922082),(250,p 0xdb66ad45d52507227965922082),(35,p 0xdb66ad45552507227965922082),(36,p 0xdb66ad45532507227964922082),(179,p 0xdb66ad455121072279238e1882),(571,p 0x358c0a1082)] ?_
  decide +kernel

theorem step264 : Forces 14 118 5 [1,0,0,0,0,0,0,4,0,2,0,0,3] [] Required := by
  refine priced 9999 [(173,p 0xdb66ad46cd4a0aaa9a269a3082),(110,p 0xdb66ad46cd4a0aaa89a69a3082),(150,p 0xdb66ad464b4a0aa289a5962882),(79,p 0xdb66ad464b4a0aa289a5922082),(55,p 0xdb66ad45ca4a0aa289a5922082),(94,p 0xdb66ad45ca4a09a289a5922082),(237,p 0xdb66ad454a4a09a289a5922082),(47,p 0xdb66ad454a4a09a28965922082),(236,p 0xdb66ad454a4a09a27964922082),(63,p 0xdb66ad454a4a08a279648e1882),(587,p 0x358c0a1082)] ?_
  decide +kernel

theorem step265 : Forces 14 118 5 [1,0,0,0,0,0,0,0,4,2,0,0,3] [] Required := by
  refine priced 58 [(4,p 0xdb66ad435692eaa689e6962882),(2,p 0x6db356a2a9a279a4922082),(2,p 0x1b356b2689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step266 : Forces 14 118 5 [1,0,0,0,0,0,0,0,0,2,4,0,3] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d628daeaa689e6962882),(2,p 0xd9ac58d628aaa9a279a4922082),(2,p 0x6cd62c9a689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step565 : Forces 14 118 6 [1,0,0,0,0,0,0,0,0,2,0,4,3] [5] Required := by
  refine priced 58 [(4,p 0x6cd5a8daeaa689e6962882),(2,p 0x6cd5a8aaa9a279a4922082),(2,p 0xd5ac9a689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6077 : Forces 14 118 9 [1,5,0,0,0,0,0,0,0,2,0,4,3] [8] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step6078 : Forces 14 118 9 [1,5,8,0,0,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 25 [(1,p 0x1b356a36baaaa278c41852082902),(1,p 0x1b356a36aaa8a268a41852082902),(1,p 0x1b356a2aaa289e58841842082102),(1,p 0x2279a294a)] ?_
  decide +kernel

theorem step6079 : Forces 14 118 9 [1,5,0,8,0,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
