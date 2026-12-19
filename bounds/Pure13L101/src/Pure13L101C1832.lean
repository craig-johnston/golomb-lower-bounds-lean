import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45445 : Forces 13 101 9 [2,1,0,0,7,6,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step45446 : Forces 13 101 9 [2,1,8,0,7,6,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step156853 : Forces 13 101 11 [2,1,0,8,7,6,0,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step156854 : Forces 13 101 11 [2,1,10,8,7,6,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step238839 : Forces 13 101 12 [2,1,0,8,7,6,10,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238840 : Forces 13 101 12 [2,1,11,8,7,6,10,0,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step238841 : Forces 13 101 12 [2,1,0,8,7,6,10,11,0,0,5,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step334211 : Forces 13 101 13 [2,1,0,8,7,6,10,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334212 : Forces 13 101 13 [2,1,12,8,7,6,10,0,11,0,5,4] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step334213 : Forces 13 101 13 [2,1,0,8,7,6,10,12,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step334214 : Forces 13 101 13 [2,1,0,8,7,6,10,0,11,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step238842 : Forces 13 101 12 [2,1,0,8,7,6,10,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334213⟩, True.intro⟩, step334214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238843 : Forces 13 101 12 [2,1,0,8,7,6,10,0,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156855 : Forces 13 101 11 [2,1,0,8,7,6,10,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238841⟩, step238842⟩, step238843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156856 : Forces 13 101 11 [2,1,0,8,7,6,0,10,0,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step238844 : Forces 13 101 12 [2,1,0,8,7,6,0,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238845 : Forces 13 101 12 [2,1,11,8,7,6,0,0,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step334215 : Forces 13 101 13 [2,1,0,8,7,6,11,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334216 : Forces 13 101 13 [2,1,12,8,7,6,11,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334217 : Forces 13 101 13 [2,1,0,8,7,6,11,12,10,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524629034618830c2),(2500,p 0x5294)] ?_
  decide +kernel

theorem step334218 : Forces 13 101 13 [2,1,0,8,7,6,11,0,10,12,5,4] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step238846 : Forces 13 101 12 [2,1,0,8,7,6,11,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334217⟩, True.intro⟩, step334218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238847 : Forces 13 101 12 [2,1,0,8,7,6,0,11,10,0,5,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step238848 : Forces 13 101 12 [2,1,0,8,7,6,0,0,10,11,5,4] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step156857 : Forces 13 101 11 [2,1,0,8,7,6,0,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238846⟩, step238847⟩, True.intro⟩, step238848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156858 : Forces 13 101 11 [2,1,0,8,7,6,0,0,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step93658 : Forces 13 101 10 [2,1,0,8,7,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156855⟩, step156856⟩, step156857⟩, step156858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45447 : Forces 13 101 9 [2,1,0,8,7,6,0,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93658
  decide +kernel

theorem step156859 : Forces 13 101 11 [2,1,0,0,7,6,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step156860 : Forces 13 101 11 [2,1,10,0,7,6,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step238849 : Forces 13 101 12 [2,1,0,10,7,6,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238850 : Forces 13 101 12 [2,1,11,10,7,6,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334219 : Forces 13 101 13 [2,1,0,10,7,6,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step334220 : Forces 13 101 13 [2,1,12,10,7,6,8,11,0,0,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step334221 : Forces 13 101 13 [2,1,0,10,7,6,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step334222 : Forces 13 101 13 [2,1,0,10,7,6,8,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238851 : Forces 13 101 12 [2,1,0,10,7,6,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step334219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334221⟩, step334222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334223 : Forces 13 101 13 [2,1,0,10,7,6,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334224 : Forces 13 101 13 [2,1,12,10,7,6,8,0,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334225 : Forces 13 101 13 [2,1,0,10,7,6,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step334226 : Forces 13 101 13 [2,1,0,10,7,6,8,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238852 : Forces 13 101 12 [2,1,0,10,7,6,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step334223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334225⟩, True.intro⟩, step334226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238853 : Forces 13 101 12 [2,1,0,10,7,6,8,0,0,11,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step156861 : Forces 13 101 11 [2,1,0,10,7,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238851⟩, step238852⟩, step238853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238854 : Forces 13 101 12 [2,1,0,0,7,6,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238855 : Forces 13 101 12 [2,1,11,0,7,6,8,10,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step238856 : Forces 13 101 12 [2,1,0,11,7,6,8,10,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step238857 : Forces 13 101 12 [2,1,0,0,7,6,8,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238858 : Forces 13 101 12 [2,1,0,0,7,6,8,10,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step156862 : Forces 13 101 11 [2,1,0,0,7,6,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238855⟩, step238856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238857⟩, step238858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238859 : Forces 13 101 12 [2,1,0,0,7,6,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238860 : Forces 13 101 12 [2,1,11,0,7,6,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334227 : Forces 13 101 13 [2,1,0,11,7,6,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334228 : Forces 13 101 13 [2,1,12,11,7,6,8,0,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334229 : Forces 13 101 13 [2,1,0,11,7,6,8,12,10,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step334230 : Forces 13 101 13 [2,1,0,11,7,6,8,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238861 : Forces 13 101 12 [2,1,0,11,7,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step334227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334229⟩, True.intro⟩, step334230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238862 : Forces 13 101 12 [2,1,0,0,7,6,8,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238863 : Forces 13 101 12 [2,1,0,0,7,6,8,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step156863 : Forces 13 101 11 [2,1,0,0,7,6,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238860⟩, step238861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238862⟩, True.intro⟩, step238863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156864 : Forces 13 101 11 [2,1,0,0,7,6,8,0,0,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x2e990838d1c318818c2),(1,p 0x2a890838d1c318818c2),(1,p 0x2a890838b1c318818c2),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step93659 : Forces 13 101 10 [2,1,0,0,7,6,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156860⟩, step156861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156862⟩, step156863⟩, step156864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45448 : Forces 13 101 9 [2,1,0,0,7,6,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93659
  decide +kernel

theorem step156865 : Forces 13 101 11 [2,1,0,0,7,6,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156866 : Forces 13 101 11 [2,1,10,0,7,6,0,8,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step238864 : Forces 13 101 12 [2,1,0,10,7,6,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238865 : Forces 13 101 12 [2,1,11,10,7,6,0,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step238866 : Forces 13 101 12 [2,1,0,10,7,6,11,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step238867 : Forces 13 101 12 [2,1,0,10,7,6,0,8,11,0,5,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step334231 : Forces 13 101 13 [2,1,0,10,7,6,0,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334232 : Forces 13 101 13 [2,1,12,10,7,6,0,8,0,11,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334233 : Forces 13 101 13 [2,1,0,10,7,6,12,8,0,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step334234 : Forces 13 101 13 [2,1,0,10,7,6,0,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238868 : Forces 13 101 12 [2,1,0,10,7,6,0,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step334231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334233⟩, True.intro⟩, step334234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156867 : Forces 13 101 11 [2,1,0,10,7,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238866⟩, True.intro⟩, step238867⟩, step238868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238869 : Forces 13 101 12 [2,1,0,0,7,6,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238870 : Forces 13 101 12 [2,1,11,0,7,6,10,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step238871 : Forces 13 101 12 [2,1,0,11,7,6,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334235 : Forces 13 101 13 [2,1,0,0,7,6,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334236 : Forces 13 101 13 [2,1,12,0,7,6,10,8,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334237 : Forces 13 101 13 [2,1,0,12,7,6,10,8,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334238 : Forces 13 101 13 [2,1,0,0,7,6,10,8,11,12,5,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step238872 : Forces 13 101 12 [2,1,0,0,7,6,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step334235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334236⟩, step334237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238873 : Forces 13 101 12 [2,1,0,0,7,6,10,8,0,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156868 : Forces 13 101 11 [2,1,0,0,7,6,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238870⟩, step238871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238872⟩, step238873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238874 : Forces 13 101 12 [2,1,0,0,7,6,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238875 : Forces 13 101 12 [2,1,11,0,7,6,0,8,10,0,5,4] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step238876 : Forces 13 101 12 [2,1,0,11,7,6,0,8,10,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334239 : Forces 13 101 13 [2,1,0,0,7,6,11,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334240 : Forces 13 101 13 [2,1,12,0,7,6,11,8,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334241 : Forces 13 101 13 [2,1,0,12,7,6,11,8,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step334242 : Forces 13 101 13 [2,1,0,0,7,6,11,8,10,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238877 : Forces 13 101 12 [2,1,0,0,7,6,11,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step334239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334240⟩, step334241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334243 : Forces 13 101 13 [2,1,0,0,7,6,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334244 : Forces 13 101 13 [2,1,12,0,7,6,0,8,10,11,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step429291 : Forces 13 101 15 [2,1,0,12,7,6,0,8,10,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429292 : Forces 13 101 15 [2,1,14,12,7,6,0,8,10,11,5,4] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step429293 : Forces 13 101 15 [2,1,0,12,7,6,14,8,10,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step396553 : Forces 13 101 14 [2,1,0,12,7,6,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step429291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334245 : Forces 13 101 13 [2,1,0,12,7,6,0,8,10,11,5,4] [] Required := by
  refine advance 4 6 ?_ step396553
  decide +kernel

theorem step334246 : Forces 13 101 13 [2,1,0,0,7,6,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step238878 : Forces 13 101 12 [2,1,0,0,7,6,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step334243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334244⟩, step334245⟩, True.intro⟩, True.intro⟩, step334246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156869 : Forces 13 101 11 [2,1,0,0,7,6,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step238874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238875⟩, step238876⟩, True.intro⟩, True.intro⟩, step238877⟩, True.intro⟩, True.intro⟩, step238878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238879 : Forces 13 101 12 [2,1,0,0,7,6,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step238880 : Forces 13 101 12 [2,1,11,0,7,6,0,8,0,10,5,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step334247 : Forces 13 101 13 [2,1,0,11,7,6,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step334248 : Forces 13 101 13 [2,1,12,11,7,6,0,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step334249 : Forces 13 101 13 [2,1,0,11,7,6,12,8,0,10,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step429294 : Forces 13 101 15 [2,1,0,11,7,6,0,8,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429295 : Forces 13 101 15 [2,1,14,11,7,6,0,8,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429296 : Forces 13 101 15 [2,1,0,11,7,6,14,8,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step396554 : Forces 13 101 14 [2,1,0,11,7,6,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step429294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334250 : Forces 13 101 13 [2,1,0,11,7,6,0,8,12,10,5,4] [] Required := by
  refine advance 4 6 ?_ step396554
  decide +kernel

theorem step238881 : Forces 13 101 12 [2,1,0,11,7,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step334247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334249⟩, True.intro⟩, step334250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238882 : Forces 13 101 12 [2,1,0,0,7,6,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238883 : Forces 13 101 12 [2,1,0,0,7,6,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156870 : Forces 13 101 11 [2,1,0,0,7,6,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step238879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238880⟩, step238881⟩, True.intro⟩, True.intro⟩, step238882⟩, True.intro⟩, step238883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93660 : Forces 13 101 10 [2,1,0,0,7,6,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156866⟩, step156867⟩, True.intro⟩, True.intro⟩, step156868⟩, True.intro⟩, step156869⟩, step156870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45449 : Forces 13 101 9 [2,1,0,0,7,6,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93660
  decide +kernel

theorem step156871 : Forces 13 101 11 [2,1,0,0,7,6,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step156872 : Forces 13 101 11 [2,1,10,0,7,6,0,0,8,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step238884 : Forces 13 101 12 [2,1,0,10,7,6,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238885 : Forces 13 101 12 [2,1,11,10,7,6,0,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step238886 : Forces 13 101 12 [2,1,0,10,7,6,11,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step334251 : Forces 13 101 13 [2,1,0,10,7,6,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step334252 : Forces 13 101 13 [2,1,12,10,7,6,0,11,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334253 : Forces 13 101 13 [2,1,0,10,7,6,12,11,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step334254 : Forces 13 101 13 [2,1,0,10,7,6,0,11,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238887 : Forces 13 101 12 [2,1,0,10,7,6,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334253⟩, True.intro⟩, True.intro⟩, step334254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334255 : Forces 13 101 13 [2,1,0,10,7,6,0,0,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step334256 : Forces 13 101 13 [2,1,12,10,7,6,0,0,8,11,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step429297 : Forces 13 101 15 [2,1,0,10,7,6,12,0,8,11,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429298 : Forces 13 101 15 [2,1,14,10,7,6,12,0,8,11,5,4] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step443323 : Forces 13 101 16 [2,1,0,10,7,6,12,14,8,11,5,4] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step443324 : Forces 13 101 16 [2,1,15,10,7,6,12,14,8,11,5,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step429299 : Forces 13 101 15 [2,1,0,10,7,6,12,14,8,11,5,4] [] Required := by
  refine splitGap ?_ step443323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396555 : Forces 13 101 14 [2,1,0,10,7,6,12,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step429297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334257 : Forces 13 101 13 [2,1,0,10,7,6,12,0,8,11,5,4] [] Required := by
  refine advance 4 6 ?_ step396555
  decide +kernel

theorem step334258 : Forces 13 101 13 [2,1,0,10,7,6,0,12,8,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238888 : Forces 13 101 12 [2,1,0,10,7,6,0,0,8,11,5,4] [] Required := by
  refine splitGap ?_ step334255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334257⟩, step334258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156873 : Forces 13 101 11 [2,1,0,10,7,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238886⟩, step238887⟩, True.intro⟩, step238888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238889 : Forces 13 101 12 [2,1,0,0,7,6,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238890 : Forces 13 101 12 [2,1,11,0,7,6,10,0,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step334259 : Forces 13 101 13 [2,1,0,11,7,6,10,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334260 : Forces 13 101 13 [2,1,12,11,7,6,10,0,8,0,5,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step429300 : Forces 13 101 15 [2,1,0,11,7,6,10,12,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429301 : Forces 13 101 15 [2,1,14,11,7,6,10,12,8,0,5,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step429302 : Forces 13 101 15 [2,1,0,11,7,6,10,12,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step396556 : Forces 13 101 14 [2,1,0,11,7,6,10,12,8,0,5,4] [] Required := by
  refine splitGap ?_ step429300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334261 : Forces 13 101 13 [2,1,0,11,7,6,10,12,8,0,5,4] [] Required := by
  refine advance 4 6 ?_ step396556
  decide +kernel

theorem step429303 : Forces 13 101 15 [2,1,0,11,7,6,10,0,8,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429304 : Forces 13 101 15 [2,1,14,11,7,6,10,0,8,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429305 : Forces 13 101 15 [2,1,0,11,7,6,10,14,8,12,5,4] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step396557 : Forces 13 101 14 [2,1,0,11,7,6,10,0,8,12,5,4] [] Required := by
  refine splitGap ?_ step429303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334262 : Forces 13 101 13 [2,1,0,11,7,6,10,0,8,12,5,4] [] Required := by
  refine advance 4 6 ?_ step396557
  decide +kernel

theorem step238891 : Forces 13 101 12 [2,1,0,11,7,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step334259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334261⟩, True.intro⟩, step334262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334263 : Forces 13 101 13 [2,1,0,0,7,6,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334264 : Forces 13 101 13 [2,1,12,0,7,6,10,11,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334265 : Forces 13 101 13 [2,1,0,12,7,6,10,11,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334266 : Forces 13 101 13 [2,1,0,0,7,6,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238892 : Forces 13 101 12 [2,1,0,0,7,6,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step334263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334264⟩, step334265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238893 : Forces 13 101 12 [2,1,0,0,7,6,10,0,8,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step156874 : Forces 13 101 11 [2,1,0,0,7,6,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238890⟩, step238891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238892⟩, True.intro⟩, step238893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238894 : Forces 13 101 12 [2,1,0,0,7,6,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238895 : Forces 13 101 12 [2,1,11,0,7,6,0,10,8,0,5,4] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step238896 : Forces 13 101 12 [2,1,0,11,7,6,0,10,8,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step334267 : Forces 13 101 13 [2,1,0,0,7,6,11,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334268 : Forces 13 101 13 [2,1,12,0,7,6,11,10,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334269 : Forces 13 101 13 [2,1,0,12,7,6,11,10,8,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step334270 : Forces 13 101 13 [2,1,0,0,7,6,11,10,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238897 : Forces 13 101 12 [2,1,0,0,7,6,11,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step334267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334268⟩, step334269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334271 : Forces 13 101 13 [2,1,0,0,7,6,0,10,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step334272 : Forces 13 101 13 [2,1,12,0,7,6,0,10,8,11,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step334273 : Forces 13 101 13 [2,1,0,12,7,6,0,10,8,11,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step334274 : Forces 13 101 13 [2,1,0,0,7,6,12,10,8,11,5,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step238898 : Forces 13 101 12 [2,1,0,0,7,6,0,10,8,11,5,4] [] Required := by
  refine splitGap ?_ step334271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334272⟩, step334273⟩, True.intro⟩, True.intro⟩, step334274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156875 : Forces 13 101 11 [2,1,0,0,7,6,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step238894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238895⟩, step238896⟩, True.intro⟩, True.intro⟩, step238897⟩, True.intro⟩, True.intro⟩, step238898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238899 : Forces 13 101 12 [2,1,0,0,7,6,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step238900 : Forces 13 101 12 [2,1,11,0,7,6,0,0,8,10,5,4] [] Required := by
  refine priced 5000 [(263,p 0x2a88e730739468a41852082902),(1316,p 0x134473982908)] ?_
  decide +kernel

theorem step238901 : Forces 13 101 12 [2,1,0,11,7,6,0,0,8,10,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step238902 : Forces 13 101 12 [2,1,0,0,7,6,11,0,8,10,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step238903 : Forces 13 101 12 [2,1,0,0,7,6,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156876 : Forces 13 101 11 [2,1,0,0,7,6,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step238899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238900⟩, step238901⟩, True.intro⟩, True.intro⟩, step238902⟩, step238903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93661 : Forces 13 101 10 [2,1,0,0,7,6,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156872⟩, step156873⟩, True.intro⟩, True.intro⟩, step156874⟩, step156875⟩, True.intro⟩, step156876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45450 : Forces 13 101 9 [2,1,0,0,7,6,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93661
  decide +kernel

theorem step45451 : Forces 13 101 9 [2,1,0,0,7,6,0,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step20051 : Forces 13 101 8 [2,1,0,0,7,6,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45446⟩, step45447⟩, True.intro⟩, True.intro⟩, step45448⟩, step45449⟩, step45450⟩, step45451⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
