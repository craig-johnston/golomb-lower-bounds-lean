import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45403 : Forces 13 101 9 [2,1,0,0,6,7,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step45404 : Forces 13 101 9 [2,1,8,0,6,7,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step45405 : Forces 13 101 9 [2,1,0,8,6,7,0,0,0,0,5,4] [] Required := by
  refine priced 9998 [(476,p 0x32cb2992730839439c834618830c2),(476,p 0x32caa990730839439c82c518828c2),(477,p 0x2e9a239ce),(1428,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step156703 : Forces 13 101 11 [2,1,0,0,6,7,8,0,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step156704 : Forces 13 101 11 [2,1,10,0,6,7,8,0,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step238477 : Forces 13 101 12 [2,1,0,10,6,7,8,0,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step238478 : Forces 13 101 12 [2,1,11,10,6,7,8,0,0,0,5,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step333838 : Forces 13 101 13 [2,1,0,10,6,7,8,11,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333839 : Forces 13 101 13 [2,1,12,10,6,7,8,11,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333840 : Forces 13 101 13 [2,1,0,10,6,7,8,11,12,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step333841 : Forces 13 101 13 [2,1,0,10,6,7,8,11,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238479 : Forces 13 101 12 [2,1,0,10,6,7,8,11,0,0,5,4] [] Required := by
  refine splitGap ?_ step333838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333840⟩, step333841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333842 : Forces 13 101 13 [2,1,0,10,6,7,8,0,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333843 : Forces 13 101 13 [2,1,12,10,6,7,8,0,11,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333844 : Forces 13 101 13 [2,1,0,10,6,7,8,12,11,0,5,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step333845 : Forces 13 101 13 [2,1,0,10,6,7,8,0,11,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238480 : Forces 13 101 12 [2,1,0,10,6,7,8,0,11,0,5,4] [] Required := by
  refine splitGap ?_ step333842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333844⟩, True.intro⟩, step333845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238481 : Forces 13 101 12 [2,1,0,10,6,7,8,0,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156705 : Forces 13 101 11 [2,1,0,10,6,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step238477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238479⟩, step238480⟩, step238481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238482 : Forces 13 101 12 [2,1,0,0,6,7,8,10,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238483 : Forces 13 101 12 [2,1,11,0,6,7,8,10,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step333846 : Forces 13 101 13 [2,1,0,11,6,7,8,10,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333847 : Forces 13 101 13 [2,1,12,11,6,7,8,10,0,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333848 : Forces 13 101 13 [2,1,0,11,6,7,8,10,12,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step333849 : Forces 13 101 13 [2,1,0,11,6,7,8,10,0,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238484 : Forces 13 101 12 [2,1,0,11,6,7,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step333846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333848⟩, step333849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238485 : Forces 13 101 12 [2,1,0,0,6,7,8,10,11,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238486 : Forces 13 101 12 [2,1,0,0,6,7,8,10,0,11,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step156706 : Forces 13 101 11 [2,1,0,0,6,7,8,10,0,0,5,4] [] Required := by
  refine splitGap ?_ step238482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238483⟩, step238484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238485⟩, step238486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238487 : Forces 13 101 12 [2,1,0,0,6,7,8,0,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238488 : Forces 13 101 12 [2,1,11,0,6,7,8,0,10,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xc98a499290712830941478c41862083102),(3,p 0x16a5084202108)] ?_
  decide +kernel

theorem step333850 : Forces 13 101 13 [2,1,0,11,6,7,8,0,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333851 : Forces 13 101 13 [2,1,12,11,6,7,8,0,10,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step429227 : Forces 13 101 15 [2,1,0,11,6,7,8,12,10,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429228 : Forces 13 101 15 [2,1,14,11,6,7,8,12,10,0,5,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step429229 : Forces 13 101 15 [2,1,0,11,6,7,8,12,10,14,5,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step396423 : Forces 13 101 14 [2,1,0,11,6,7,8,12,10,0,5,4] [] Required := by
  refine splitGap ?_ step429227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333852 : Forces 13 101 13 [2,1,0,11,6,7,8,12,10,0,5,4] [] Required := by
  refine advance 4 6 ?_ step396423
  decide +kernel

theorem step333853 : Forces 13 101 13 [2,1,0,11,6,7,8,0,10,12,5,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step238489 : Forces 13 101 12 [2,1,0,11,6,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step333850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333852⟩, True.intro⟩, step333853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238490 : Forces 13 101 12 [2,1,0,0,6,7,8,11,10,0,5,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step238491 : Forces 13 101 12 [2,1,0,0,6,7,8,0,10,11,5,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step156707 : Forces 13 101 11 [2,1,0,0,6,7,8,0,10,0,5,4] [] Required := by
  refine splitGap ?_ step238487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238488⟩, step238489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238490⟩, True.intro⟩, step238491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156708 : Forces 13 101 11 [2,1,0,0,6,7,8,0,0,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step93633 : Forces 13 101 10 [2,1,0,0,6,7,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step156703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156704⟩, step156705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156706⟩, step156707⟩, step156708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45406 : Forces 13 101 9 [2,1,0,0,6,7,8,0,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93633
  decide +kernel

theorem step156709 : Forces 13 101 11 [2,1,0,0,6,7,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step156710 : Forces 13 101 11 [2,1,10,0,6,7,0,8,0,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step238492 : Forces 13 101 12 [2,1,0,10,6,7,0,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step238493 : Forces 13 101 12 [2,1,11,10,6,7,0,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step238494 : Forces 13 101 12 [2,1,0,10,6,7,11,8,0,0,5,4] [] Required := by
  refine priced 12 [(1,p 0x65931281493894984a4a34618830c2)] ?_
  decide +kernel

theorem step238495 : Forces 13 101 12 [2,1,0,10,6,7,0,8,11,0,5,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step238496 : Forces 13 101 12 [2,1,0,10,6,7,0,8,0,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156711 : Forces 13 101 11 [2,1,0,10,6,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238494⟩, True.intro⟩, step238495⟩, step238496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238497 : Forces 13 101 12 [2,1,0,0,6,7,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step238498 : Forces 13 101 12 [2,1,11,0,6,7,10,8,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step238499 : Forces 13 101 12 [2,1,0,11,6,7,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step333854 : Forces 13 101 13 [2,1,0,0,6,7,10,8,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333855 : Forces 13 101 13 [2,1,12,0,6,7,10,8,11,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333856 : Forces 13 101 13 [2,1,0,12,6,7,10,8,11,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333857 : Forces 13 101 13 [2,1,0,0,6,7,10,8,11,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step238500 : Forces 13 101 12 [2,1,0,0,6,7,10,8,11,0,5,4] [] Required := by
  refine splitGap ?_ step333854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333855⟩, step333856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333858 : Forces 13 101 13 [2,1,0,0,6,7,10,8,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step333859 : Forces 13 101 13 [2,1,12,0,6,7,10,8,0,11,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333860 : Forces 13 101 13 [2,1,0,12,6,7,10,8,0,11,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step333861 : Forces 13 101 13 [2,1,0,0,6,7,10,8,12,11,5,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step238501 : Forces 13 101 12 [2,1,0,0,6,7,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step333858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333859⟩, step333860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156712 : Forces 13 101 11 [2,1,0,0,6,7,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step238497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238498⟩, step238499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238500⟩, step238501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238502 : Forces 13 101 12 [2,1,0,0,6,7,0,8,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238503 : Forces 13 101 12 [2,1,11,0,6,7,0,8,10,0,5,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step333862 : Forces 13 101 13 [2,1,0,11,6,7,0,8,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step333863 : Forces 13 101 13 [2,1,12,11,6,7,0,8,10,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333864 : Forces 13 101 13 [2,1,0,11,6,7,12,8,10,0,5,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333865 : Forces 13 101 13 [2,1,0,11,6,7,0,8,10,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238504 : Forces 13 101 12 [2,1,0,11,6,7,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step333862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333864⟩, True.intro⟩, True.intro⟩, step333865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238505 : Forces 13 101 12 [2,1,0,0,6,7,11,8,10,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step333866 : Forces 13 101 13 [2,1,0,0,6,7,0,8,10,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step333867 : Forces 13 101 13 [2,1,12,0,6,7,0,8,10,11,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333868 : Forces 13 101 13 [2,1,0,12,6,7,0,8,10,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step333869 : Forces 13 101 13 [2,1,0,0,6,7,12,8,10,11,5,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step238506 : Forces 13 101 12 [2,1,0,0,6,7,0,8,10,11,5,4] [] Required := by
  refine splitGap ?_ step333866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333867⟩, step333868⟩, True.intro⟩, True.intro⟩, step333869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156713 : Forces 13 101 11 [2,1,0,0,6,7,0,8,10,0,5,4] [] Required := by
  refine splitGap ?_ step238502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238503⟩, step238504⟩, True.intro⟩, True.intro⟩, step238505⟩, True.intro⟩, True.intro⟩, step238506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238507 : Forces 13 101 12 [2,1,0,0,6,7,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step238508 : Forces 13 101 12 [2,1,11,0,6,7,0,8,0,10,5,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step333870 : Forces 13 101 13 [2,1,0,11,6,7,0,8,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333871 : Forces 13 101 13 [2,1,12,11,6,7,0,8,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333872 : Forces 13 101 13 [2,1,0,11,6,7,12,8,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step429230 : Forces 13 101 15 [2,1,0,11,6,7,0,8,12,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429231 : Forces 13 101 15 [2,1,14,11,6,7,0,8,12,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429232 : Forces 13 101 15 [2,1,0,11,6,7,14,8,12,10,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step396424 : Forces 13 101 14 [2,1,0,11,6,7,0,8,12,10,5,4] [] Required := by
  refine splitGap ?_ step429230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333873 : Forces 13 101 13 [2,1,0,11,6,7,0,8,12,10,5,4] [] Required := by
  refine advance 4 6 ?_ step396424
  decide +kernel

theorem step238509 : Forces 13 101 12 [2,1,0,11,6,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step333870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333872⟩, True.intro⟩, step333873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238510 : Forces 13 101 12 [2,1,0,0,6,7,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step238511 : Forces 13 101 12 [2,1,0,0,6,7,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156714 : Forces 13 101 11 [2,1,0,0,6,7,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step238507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238508⟩, step238509⟩, True.intro⟩, True.intro⟩, step238510⟩, True.intro⟩, step238511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93634 : Forces 13 101 10 [2,1,0,0,6,7,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step156709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156710⟩, step156711⟩, True.intro⟩, True.intro⟩, step156712⟩, True.intro⟩, step156713⟩, step156714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45407 : Forces 13 101 9 [2,1,0,0,6,7,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93634
  decide +kernel

theorem step156715 : Forces 13 101 11 [2,1,0,0,6,7,0,0,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step156716 : Forces 13 101 11 [2,1,10,0,6,7,0,0,8,0,5,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step238512 : Forces 13 101 12 [2,1,0,10,6,7,0,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step238513 : Forces 13 101 12 [2,1,11,10,6,7,0,0,8,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step333874 : Forces 13 101 13 [2,1,0,10,6,7,11,0,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333875 : Forces 13 101 13 [2,1,12,10,6,7,11,0,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333876 : Forces 13 101 13 [2,1,0,10,6,7,11,12,8,0,5,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step429233 : Forces 13 101 15 [2,1,0,10,6,7,11,0,8,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429234 : Forces 13 101 15 [2,1,14,10,6,7,11,0,8,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429235 : Forces 13 101 15 [2,1,0,10,6,7,11,14,8,12,5,4] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step396425 : Forces 13 101 14 [2,1,0,10,6,7,11,0,8,12,5,4] [] Required := by
  refine splitGap ?_ step429233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333877 : Forces 13 101 13 [2,1,0,10,6,7,11,0,8,12,5,4] [] Required := by
  refine advance 4 6 ?_ step396425
  decide +kernel

theorem step238514 : Forces 13 101 12 [2,1,0,10,6,7,11,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step333874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333876⟩, True.intro⟩, step333877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333878 : Forces 13 101 13 [2,1,0,10,6,7,0,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step333879 : Forces 13 101 13 [2,1,12,10,6,7,0,11,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333880 : Forces 13 101 13 [2,1,0,10,6,7,12,11,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step429236 : Forces 13 101 15 [2,1,0,10,6,7,0,11,8,12,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429237 : Forces 13 101 15 [2,1,14,10,6,7,0,11,8,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429238 : Forces 13 101 15 [2,1,0,10,6,7,14,11,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step396426 : Forces 13 101 14 [2,1,0,10,6,7,0,11,8,12,5,4] [] Required := by
  refine splitGap ?_ step429236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333881 : Forces 13 101 13 [2,1,0,10,6,7,0,11,8,12,5,4] [] Required := by
  refine advance 4 6 ?_ step396426
  decide +kernel

theorem step238515 : Forces 13 101 12 [2,1,0,10,6,7,0,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333880⟩, True.intro⟩, True.intro⟩, step333881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238516 : Forces 13 101 12 [2,1,0,10,6,7,0,0,8,11,5,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step156717 : Forces 13 101 11 [2,1,0,10,6,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238514⟩, step238515⟩, True.intro⟩, step238516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238517 : Forces 13 101 12 [2,1,0,0,6,7,10,0,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step238518 : Forces 13 101 12 [2,1,11,0,6,7,10,0,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step238519 : Forces 13 101 12 [2,1,0,11,6,7,10,0,8,0,5,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step333882 : Forces 13 101 13 [2,1,0,0,6,7,10,11,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step333883 : Forces 13 101 13 [2,1,12,0,6,7,10,11,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step429239 : Forces 13 101 15 [2,1,0,12,6,7,10,11,8,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429240 : Forces 13 101 15 [2,1,14,12,6,7,10,11,8,0,5,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step429241 : Forces 13 101 15 [2,1,0,12,6,7,10,11,8,14,5,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step396427 : Forces 13 101 14 [2,1,0,12,6,7,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step429239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333884 : Forces 13 101 13 [2,1,0,12,6,7,10,11,8,0,5,4] [] Required := by
  refine advance 4 6 ?_ step396427
  decide +kernel

theorem step333885 : Forces 13 101 13 [2,1,0,0,6,7,10,11,8,12,5,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step238520 : Forces 13 101 12 [2,1,0,0,6,7,10,11,8,0,5,4] [] Required := by
  refine splitGap ?_ step333882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333883⟩, step333884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238521 : Forces 13 101 12 [2,1,0,0,6,7,10,0,8,11,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step156718 : Forces 13 101 11 [2,1,0,0,6,7,10,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step238517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238518⟩, step238519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step238520⟩, True.intro⟩, step238521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238522 : Forces 13 101 12 [2,1,0,0,6,7,0,10,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step238523 : Forces 13 101 12 [2,1,11,0,6,7,0,10,8,0,5,4] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520a92730939478c41862083102),(715,p 0x16a50739c2108),(1428,p 0xa52839ce)] ?_
  decide +kernel

theorem step333886 : Forces 13 101 13 [2,1,0,11,6,7,0,10,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step333887 : Forces 13 101 13 [2,1,12,11,6,7,0,10,8,0,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333888 : Forces 13 101 13 [2,1,0,11,6,7,12,10,8,0,5,4] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c5205a8e34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step333889 : Forces 13 101 13 [2,1,0,11,6,7,0,10,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step238524 : Forces 13 101 12 [2,1,0,11,6,7,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step333886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333888⟩, True.intro⟩, True.intro⟩, step333889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238525 : Forces 13 101 12 [2,1,0,0,6,7,11,10,8,0,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step333890 : Forces 13 101 13 [2,1,0,0,6,7,0,10,8,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step333891 : Forces 13 101 13 [2,1,12,0,6,7,0,10,8,11,5,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step333892 : Forces 13 101 13 [2,1,0,12,6,7,0,10,8,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step333893 : Forces 13 101 13 [2,1,0,0,6,7,12,10,8,11,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step238526 : Forces 13 101 12 [2,1,0,0,6,7,0,10,8,11,5,4] [] Required := by
  refine splitGap ?_ step333890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333891⟩, step333892⟩, True.intro⟩, True.intro⟩, step333893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156719 : Forces 13 101 11 [2,1,0,0,6,7,0,10,8,0,5,4] [] Required := by
  refine splitGap ?_ step238522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238523⟩, step238524⟩, True.intro⟩, True.intro⟩, step238525⟩, True.intro⟩, True.intro⟩, step238526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238527 : Forces 13 101 12 [2,1,0,0,6,7,0,0,8,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step238528 : Forces 13 101 12 [2,1,11,0,6,7,0,0,8,10,5,4] [] Required := by
  refine priced 5000 [(263,p 0x2a88e730739468a41852082902),(1316,p 0x134473982908)] ?_
  decide +kernel

theorem step333894 : Forces 13 101 13 [2,1,0,11,6,7,0,0,8,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step333895 : Forces 13 101 13 [2,1,12,11,6,7,0,0,8,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333896 : Forces 13 101 13 [2,1,0,11,6,7,12,0,8,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step429242 : Forces 13 101 15 [2,1,0,11,6,7,0,12,8,10,5,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429243 : Forces 13 101 15 [2,1,14,11,6,7,0,12,8,10,5,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429244 : Forces 13 101 15 [2,1,0,11,6,7,14,12,8,10,5,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step396428 : Forces 13 101 14 [2,1,0,11,6,7,0,12,8,10,5,4] [] Required := by
  refine splitGap ?_ step429242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333897 : Forces 13 101 13 [2,1,0,11,6,7,0,12,8,10,5,4] [] Required := by
  refine advance 4 6 ?_ step396428
  decide +kernel

theorem step238529 : Forces 13 101 12 [2,1,0,11,6,7,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step333894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333896⟩, step333897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step238530 : Forces 13 101 12 [2,1,0,0,6,7,11,0,8,10,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step238531 : Forces 13 101 12 [2,1,0,0,6,7,0,11,8,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step156720 : Forces 13 101 11 [2,1,0,0,6,7,0,0,8,10,5,4] [] Required := by
  refine splitGap ?_ step238527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step238528⟩, step238529⟩, True.intro⟩, True.intro⟩, step238530⟩, step238531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93635 : Forces 13 101 10 [2,1,0,0,6,7,0,0,8,0,5,4] [] Required := by
  refine splitGap ?_ step156715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156716⟩, step156717⟩, True.intro⟩, True.intro⟩, step156718⟩, step156719⟩, True.intro⟩, step156720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45408 : Forces 13 101 9 [2,1,0,0,6,7,0,0,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93635
  decide +kernel

theorem step45409 : Forces 13 101 9 [2,1,0,0,6,7,0,0,0,8,5,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step20043 : Forces 13 101 8 [2,1,0,0,6,7,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step45403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45404⟩, step45405⟩, True.intro⟩, True.intro⟩, step45406⟩, step45407⟩, step45408⟩, step45409⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
