import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45550 : Forces 13 101 9 [2,1,0,0,0,0,0,6,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step45551 : Forces 13 101 9 [2,1,8,0,0,0,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157249 : Forces 13 101 11 [2,1,0,8,0,0,0,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step157250 : Forces 13 101 11 [2,1,10,8,0,0,0,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step157251 : Forces 13 101 11 [2,1,0,8,10,0,0,6,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step239826 : Forces 13 101 12 [2,1,0,8,0,10,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239827 : Forces 13 101 12 [2,1,11,8,0,10,0,6,7,0,5,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step239828 : Forces 13 101 12 [2,1,0,8,11,10,0,6,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335292 : Forces 13 101 13 [2,1,0,8,0,10,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335293 : Forces 13 101 13 [2,1,12,8,0,10,11,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step429456 : Forces 13 101 15 [2,1,0,8,12,10,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429457 : Forces 13 101 15 [2,1,14,8,12,10,11,6,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step429458 : Forces 13 101 15 [2,1,0,8,12,10,11,6,7,14,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step396878 : Forces 13 101 14 [2,1,0,8,12,10,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step429456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335294 : Forces 13 101 13 [2,1,0,8,12,10,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step396878
  decide +kernel

theorem step335295 : Forces 13 101 13 [2,1,0,8,0,10,11,6,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239829 : Forces 13 101 12 [2,1,0,8,0,10,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335293⟩, True.intro⟩, step335294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239830 : Forces 13 101 12 [2,1,0,8,0,10,0,6,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157252 : Forces 13 101 11 [2,1,0,8,0,10,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239827⟩, True.intro⟩, step239828⟩, True.intro⟩, step239829⟩, True.intro⟩, True.intro⟩, step239830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239831 : Forces 13 101 12 [2,1,0,8,0,0,10,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239832 : Forces 13 101 12 [2,1,11,8,0,0,10,6,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4133c62902946),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step239833 : Forces 13 101 12 [2,1,0,8,11,0,10,6,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step335296 : Forces 13 101 13 [2,1,0,8,0,11,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335297 : Forces 13 101 13 [2,1,12,8,0,11,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335298 : Forces 13 101 13 [2,1,0,8,12,11,10,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step335299 : Forces 13 101 13 [2,1,0,8,0,11,10,6,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239834 : Forces 13 101 12 [2,1,0,8,0,11,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335297⟩, True.intro⟩, step335298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239835 : Forces 13 101 12 [2,1,0,8,0,0,10,6,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157253 : Forces 13 101 11 [2,1,0,8,0,0,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239832⟩, True.intro⟩, step239833⟩, step239834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157254 : Forces 13 101 11 [2,1,0,8,0,0,0,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93724 : Forces 13 101 10 [2,1,0,8,0,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step157249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157250⟩, True.intro⟩, step157251⟩, step157252⟩, step157253⟩, True.intro⟩, True.intro⟩, step157254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45552 : Forces 13 101 9 [2,1,0,8,0,0,0,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93724
  decide +kernel

theorem step157255 : Forces 13 101 11 [2,1,0,0,8,0,0,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step157256 : Forces 13 101 11 [2,1,10,0,8,0,0,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step157257 : Forces 13 101 11 [2,1,0,10,8,0,0,6,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step239836 : Forces 13 101 12 [2,1,0,0,8,10,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239837 : Forces 13 101 12 [2,1,11,0,8,10,0,6,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step239838 : Forces 13 101 12 [2,1,0,11,8,10,0,6,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335300 : Forces 13 101 13 [2,1,0,0,8,10,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335301 : Forces 13 101 13 [2,1,12,0,8,10,11,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335302 : Forces 13 101 13 [2,1,0,12,8,10,11,6,7,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335303 : Forces 13 101 13 [2,1,0,0,8,10,11,6,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step239839 : Forces 13 101 12 [2,1,0,0,8,10,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335301⟩, step335302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239840 : Forces 13 101 12 [2,1,0,0,8,10,0,6,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step157258 : Forces 13 101 11 [2,1,0,0,8,10,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239837⟩, step239838⟩, True.intro⟩, True.intro⟩, step239839⟩, True.intro⟩, True.intro⟩, step239840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157259 : Forces 13 101 11 [2,1,0,0,8,0,10,6,7,0,5,4] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step157260 : Forces 13 101 11 [2,1,0,0,8,0,0,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93725 : Forces 13 101 10 [2,1,0,0,8,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step157255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157256⟩, step157257⟩, True.intro⟩, step157258⟩, step157259⟩, True.intro⟩, True.intro⟩, step157260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45553 : Forces 13 101 9 [2,1,0,0,8,0,0,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93725
  decide +kernel

theorem step157261 : Forces 13 101 11 [2,1,0,0,0,8,0,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157262 : Forces 13 101 11 [2,1,10,0,0,8,0,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step239841 : Forces 13 101 12 [2,1,0,10,0,8,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step239842 : Forces 13 101 12 [2,1,11,10,0,8,0,6,7,0,5,4] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step335304 : Forces 13 101 13 [2,1,0,10,11,8,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335305 : Forces 13 101 13 [2,1,12,10,11,8,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step429459 : Forces 13 101 15 [2,1,0,10,11,8,12,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429460 : Forces 13 101 15 [2,1,14,10,11,8,12,6,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step429461 : Forces 13 101 15 [2,1,0,10,11,8,12,6,7,14,5,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step396879 : Forces 13 101 14 [2,1,0,10,11,8,12,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step429459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335306 : Forces 13 101 13 [2,1,0,10,11,8,12,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step396879
  decide +kernel

theorem step335307 : Forces 13 101 13 [2,1,0,10,11,8,0,6,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239843 : Forces 13 101 12 [2,1,0,10,11,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335306⟩, True.intro⟩, True.intro⟩, step335307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335308 : Forces 13 101 13 [2,1,0,10,0,8,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335309 : Forces 13 101 13 [2,1,12,10,0,8,11,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step429462 : Forces 13 101 15 [2,1,0,10,12,8,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429463 : Forces 13 101 15 [2,1,14,10,12,8,11,6,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step429464 : Forces 13 101 15 [2,1,0,10,12,8,11,6,7,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step396880 : Forces 13 101 14 [2,1,0,10,12,8,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step429462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335310 : Forces 13 101 13 [2,1,0,10,12,8,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step396880
  decide +kernel

theorem step335311 : Forces 13 101 13 [2,1,0,10,0,8,11,6,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239844 : Forces 13 101 12 [2,1,0,10,0,8,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335309⟩, True.intro⟩, step335310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239845 : Forces 13 101 12 [2,1,0,10,0,8,0,6,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step157263 : Forces 13 101 11 [2,1,0,10,0,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239842⟩, True.intro⟩, step239843⟩, True.intro⟩, step239844⟩, True.intro⟩, True.intro⟩, step239845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239846 : Forces 13 101 12 [2,1,0,0,10,8,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step239847 : Forces 13 101 12 [2,1,11,0,10,8,0,6,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step335312 : Forces 13 101 13 [2,1,0,11,10,8,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step335313 : Forces 13 101 13 [2,1,12,11,10,8,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335314 : Forces 13 101 13 [2,1,0,11,10,8,12,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step335315 : Forces 13 101 13 [2,1,0,11,10,8,0,6,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239848 : Forces 13 101 12 [2,1,0,11,10,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335314⟩, True.intro⟩, True.intro⟩, step335315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335316 : Forces 13 101 13 [2,1,0,0,10,8,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335317 : Forces 13 101 13 [2,1,12,0,10,8,11,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335318 : Forces 13 101 13 [2,1,0,12,10,8,11,6,7,0,5,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step335319 : Forces 13 101 13 [2,1,0,0,10,8,11,6,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239849 : Forces 13 101 12 [2,1,0,0,10,8,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335317⟩, step335318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239850 : Forces 13 101 12 [2,1,0,0,10,8,0,6,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step157264 : Forces 13 101 11 [2,1,0,0,10,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239847⟩, step239848⟩, True.intro⟩, True.intro⟩, step239849⟩, True.intro⟩, True.intro⟩, step239850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239851 : Forces 13 101 12 [2,1,0,0,0,8,10,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239852 : Forces 13 101 12 [2,1,11,0,0,8,10,6,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step335320 : Forces 13 101 13 [2,1,0,11,0,8,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335321 : Forces 13 101 13 [2,1,12,11,0,8,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335322 : Forces 13 101 13 [2,1,0,11,12,8,10,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335323 : Forces 13 101 13 [2,1,0,11,0,8,10,6,7,12,5,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step239853 : Forces 13 101 12 [2,1,0,11,0,8,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335321⟩, True.intro⟩, step335322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335324 : Forces 13 101 13 [2,1,0,0,11,8,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335325 : Forces 13 101 13 [2,1,12,0,11,8,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335326 : Forces 13 101 13 [2,1,0,12,11,8,10,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step335327 : Forces 13 101 13 [2,1,0,0,11,8,10,6,7,12,5,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step239854 : Forces 13 101 12 [2,1,0,0,11,8,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335325⟩, step335326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239855 : Forces 13 101 12 [2,1,0,0,0,8,10,6,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157265 : Forces 13 101 11 [2,1,0,0,0,8,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239852⟩, step239853⟩, step239854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157266 : Forces 13 101 11 [2,1,0,0,0,8,0,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93726 : Forces 13 101 10 [2,1,0,0,0,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step157261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157262⟩, step157263⟩, step157264⟩, True.intro⟩, step157265⟩, True.intro⟩, True.intro⟩, step157266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45554 : Forces 13 101 9 [2,1,0,0,0,8,0,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93726
  decide +kernel

theorem step157267 : Forces 13 101 11 [2,1,0,0,0,0,8,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157268 : Forces 13 101 11 [2,1,10,0,0,0,8,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step239856 : Forces 13 101 12 [2,1,0,10,0,0,8,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239857 : Forces 13 101 12 [2,1,11,10,0,0,8,6,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step239858 : Forces 13 101 12 [2,1,0,10,11,0,8,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step335328 : Forces 13 101 13 [2,1,0,10,0,11,8,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335329 : Forces 13 101 13 [2,1,12,10,0,11,8,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335330 : Forces 13 101 13 [2,1,0,10,12,11,8,6,7,0,5,4] [] Required := by
  refine priced 10000 [(1000,p 0xc98a48c520528e2c518828c2),(333,p 0x1c318818c2)] ?_
  decide +kernel

theorem step335331 : Forces 13 101 13 [2,1,0,10,0,11,8,6,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239859 : Forces 13 101 12 [2,1,0,10,0,11,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335329⟩, True.intro⟩, step335330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239860 : Forces 13 101 12 [2,1,0,10,0,0,8,6,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157269 : Forces 13 101 11 [2,1,0,10,0,0,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239857⟩, True.intro⟩, step239858⟩, step239859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157270 : Forces 13 101 11 [2,1,0,0,10,0,8,6,7,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x19314918a40c51c992629134618828c2),(714,p 0x19314918a40b51c992628f2c518828c2),(536,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step239861 : Forces 13 101 12 [2,1,0,0,0,10,8,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239862 : Forces 13 101 12 [2,1,11,0,0,10,8,6,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step335332 : Forces 13 101 13 [2,1,0,11,0,10,8,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step335333 : Forces 13 101 13 [2,1,12,11,0,10,8,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step335334 : Forces 13 101 13 [2,1,0,11,12,10,8,6,7,0,5,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step335335 : Forces 13 101 13 [2,1,0,11,0,10,8,6,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239863 : Forces 13 101 12 [2,1,0,11,0,10,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step335332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335333⟩, True.intro⟩, step335334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239864 : Forces 13 101 12 [2,1,0,0,11,10,8,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step239865 : Forces 13 101 12 [2,1,0,0,0,10,8,6,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step157271 : Forces 13 101 11 [2,1,0,0,0,10,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step239861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239862⟩, step239863⟩, step239864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157272 : Forces 13 101 11 [2,1,0,0,0,0,8,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step93727 : Forces 13 101 10 [2,1,0,0,0,0,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step157267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157268⟩, step157269⟩, step157270⟩, step157271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45555 : Forces 13 101 9 [2,1,0,0,0,0,8,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93727
  decide +kernel

theorem step45556 : Forces 13 101 9 [2,1,0,0,0,0,0,6,7,8,5,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step20070 : Forces 13 101 8 [2,1,0,0,0,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step45550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45551⟩, step45552⟩, step45553⟩, step45554⟩, step45555⟩, True.intro⟩, True.intro⟩, step45556⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
