import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24055 : Forces 13 101 9 [1,2,0,0,0,0,7,5,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step24056 : Forces 13 101 9 [1,2,8,0,0,0,7,5,0,6,0,4] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e58841842082102)] ?_
  decide +kernel

theorem step53838 : Forces 13 101 10 [1,2,0,8,0,0,7,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53839 : Forces 13 101 10 [1,2,9,8,0,0,7,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53840 : Forces 13 101 10 [1,2,0,8,9,0,7,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104838 : Forces 13 101 11 [1,2,0,8,0,9,7,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104839 : Forces 13 101 11 [1,2,10,8,0,9,7,5,0,6,0,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step104840 : Forces 13 101 11 [1,2,0,8,10,9,7,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104841 : Forces 13 101 11 [1,2,0,8,0,9,7,5,10,6,0,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step104842 : Forces 13 101 11 [1,2,0,8,0,9,7,5,0,6,10,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step53841 : Forces 13 101 10 [1,2,0,8,0,9,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104839⟩, True.intro⟩, step104840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104841⟩, True.intro⟩, step104842⟩, True.intro⟩
  decide +kernel

theorem step53842 : Forces 13 101 10 [1,2,0,8,0,0,7,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step104843 : Forces 13 101 11 [1,2,0,8,0,0,7,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104844 : Forces 13 101 11 [1,2,10,8,0,0,7,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step170283 : Forces 13 101 12 [1,2,0,8,10,0,7,5,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170284 : Forces 13 101 12 [1,2,11,8,10,0,7,5,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170285 : Forces 13 101 12 [1,2,0,8,10,11,7,5,0,6,9,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step170286 : Forces 13 101 12 [1,2,0,8,10,0,7,5,11,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step104845 : Forces 13 101 11 [1,2,0,8,10,0,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step170283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170284⟩, True.intro⟩, True.intro⟩, step170285⟩, True.intro⟩, True.intro⟩, step170286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170287 : Forces 13 101 12 [1,2,0,8,0,10,7,5,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170288 : Forces 13 101 12 [1,2,11,8,0,10,7,5,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170289 : Forces 13 101 12 [1,2,0,8,11,10,7,5,0,6,9,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step170290 : Forces 13 101 12 [1,2,0,8,0,10,7,5,11,6,9,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step104846 : Forces 13 101 11 [1,2,0,8,0,10,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step170287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170288⟩, True.intro⟩, step170289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104847 : Forces 13 101 11 [1,2,0,8,0,0,7,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53843 : Forces 13 101 10 [1,2,0,8,0,0,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step104843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104844⟩, True.intro⟩, step104845⟩, step104846⟩, True.intro⟩, True.intro⟩, step104847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24057 : Forces 13 101 9 [1,2,0,8,0,0,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53839⟩, True.intro⟩, step53840⟩, step53841⟩, True.intro⟩, True.intro⟩, step53842⟩, True.intro⟩, step53843⟩, True.intro⟩
  decide +kernel

theorem step53844 : Forces 13 101 10 [1,2,0,0,8,0,7,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53845 : Forces 13 101 10 [1,2,9,0,8,0,7,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53846 : Forces 13 101 10 [1,2,0,9,8,0,7,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step104848 : Forces 13 101 11 [1,2,0,0,8,9,7,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step104849 : Forces 13 101 11 [1,2,10,0,8,9,7,5,0,6,0,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step104850 : Forces 13 101 11 [1,2,0,10,8,9,7,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104851 : Forces 13 101 11 [1,2,0,0,8,9,7,5,10,6,0,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step104852 : Forces 13 101 11 [1,2,0,0,8,9,7,5,0,6,10,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step53847 : Forces 13 101 10 [1,2,0,0,8,9,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104849⟩, step104850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104851⟩, True.intro⟩, step104852⟩, True.intro⟩
  decide +kernel

theorem step53848 : Forces 13 101 10 [1,2,0,0,8,0,7,5,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step104853 : Forces 13 101 11 [1,2,0,0,8,0,7,5,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104854 : Forces 13 101 11 [1,2,10,0,8,0,7,5,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step170291 : Forces 13 101 12 [1,2,0,10,8,0,7,5,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170292 : Forces 13 101 12 [1,2,11,10,8,0,7,5,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170293 : Forces 13 101 12 [1,2,0,10,8,11,7,5,0,6,9,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step170294 : Forces 13 101 12 [1,2,0,10,8,0,7,5,11,6,9,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step104855 : Forces 13 101 11 [1,2,0,10,8,0,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step170291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170292⟩, True.intro⟩, True.intro⟩, step170293⟩, True.intro⟩, True.intro⟩, step170294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170295 : Forces 13 101 12 [1,2,0,0,8,10,7,5,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step170296 : Forces 13 101 12 [1,2,11,0,8,10,7,5,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170297 : Forces 13 101 12 [1,2,0,11,8,10,7,5,0,6,9,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step170298 : Forces 13 101 12 [1,2,0,0,8,10,7,5,11,6,9,4] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step104856 : Forces 13 101 11 [1,2,0,0,8,10,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step170295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170296⟩, step170297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104857 : Forces 13 101 11 [1,2,0,0,8,0,7,5,10,6,9,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53849 : Forces 13 101 10 [1,2,0,0,8,0,7,5,0,6,9,4] [] Required := by
  refine splitGap ?_ step104853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104854⟩, step104855⟩, True.intro⟩, step104856⟩, True.intro⟩, True.intro⟩, step104857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24058 : Forces 13 101 9 [1,2,0,0,8,0,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53845⟩, step53846⟩, True.intro⟩, step53847⟩, True.intro⟩, True.intro⟩, step53848⟩, True.intro⟩, step53849⟩, True.intro⟩
  decide +kernel

theorem step53850 : Forces 13 101 10 [1,2,0,0,0,8,7,5,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53851 : Forces 13 101 10 [1,2,9,0,0,8,7,5,0,6,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step104858 : Forces 13 101 11 [1,2,0,9,0,8,7,5,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104859 : Forces 13 101 11 [1,2,10,9,0,8,7,5,0,6,0,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step104860 : Forces 13 101 11 [1,2,0,9,10,8,7,5,0,6,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104861 : Forces 13 101 11 [1,2,0,9,0,8,7,5,10,6,0,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step104862 : Forces 13 101 11 [1,2,0,9,0,8,7,5,0,6,10,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step53852 : Forces 13 101 10 [1,2,0,9,0,8,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step104858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104859⟩, True.intro⟩, step104860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104861⟩, True.intro⟩, step104862⟩, True.intro⟩
  decide +kernel

theorem step53853 : Forces 13 101 10 [1,2,0,0,9,8,7,5,0,6,0,4] [] Required := by
  refine priced 9999 [(333,p 0x3262d464c4a05a4e292612929134618830c2),(667,p 0xc98b515292812938d24418820c2),(667,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step53854 : Forces 13 101 10 [1,2,0,0,0,8,7,5,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step53855 : Forces 13 101 10 [1,2,0,0,0,8,7,5,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step24059 : Forces 13 101 9 [1,2,0,0,0,8,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step53850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53851⟩, step53852⟩, step53853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53854⟩, True.intro⟩, step53855⟩, True.intro⟩
  decide +kernel

theorem step24060 : Forces 13 101 9 [1,2,0,0,0,0,7,5,8,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step24061 : Forces 13 101 9 [1,2,0,0,0,0,7,5,0,6,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10930 : Forces 13 101 8 [1,2,0,0,0,0,7,5,0,6,0,4] [] Required := by
  refine splitGap ?_ step24055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24056⟩, step24057⟩, step24058⟩, step24059⟩, True.intro⟩, True.intro⟩, step24060⟩, True.intro⟩, step24061⟩, True.intro⟩
  decide +kernel

theorem step10931 : Forces 13 101 8 [1,2,0,0,0,0,0,5,7,6,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step24062 : Forces 13 101 9 [1,2,0,0,0,0,0,5,0,6,7,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step24063 : Forces 13 101 9 [1,2,8,0,0,0,0,5,0,6,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step53856 : Forces 13 101 10 [1,2,0,8,0,0,0,5,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step53857 : Forces 13 101 10 [1,2,9,8,0,0,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53858 : Forces 13 101 10 [1,2,0,8,9,0,0,5,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step104863 : Forces 13 101 11 [1,2,0,8,0,9,0,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104864 : Forces 13 101 11 [1,2,10,8,0,9,0,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257910 : Forces 13 101 13 [1,2,0,8,10,9,0,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step257911 : Forces 13 101 13 [1,2,12,8,10,9,0,5,0,6,7,4] [] Required := by
  refine priced 5 [(1,p 0x1525282239cc),(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step257912 : Forces 13 101 13 [1,2,0,8,10,9,12,5,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step257913 : Forces 13 101 13 [1,2,0,8,10,9,0,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170299 : Forces 13 101 12 [1,2,0,8,10,9,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257912⟩, True.intro⟩, step257913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104865 : Forces 13 101 11 [1,2,0,8,10,9,0,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170299
  decide +kernel

theorem step257914 : Forces 13 101 13 [1,2,0,8,0,9,10,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257915 : Forces 13 101 13 [1,2,12,8,0,9,10,5,0,6,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404775 : Forces 13 101 15 [1,2,0,8,12,9,10,5,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404776 : Forces 13 101 15 [1,2,14,8,12,9,10,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404777 : Forces 13 101 15 [1,2,0,8,12,9,10,5,14,6,7,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step350829 : Forces 13 101 14 [1,2,0,8,12,9,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step404775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257916 : Forces 13 101 13 [1,2,0,8,12,9,10,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350829
  decide +kernel

theorem step257917 : Forces 13 101 13 [1,2,0,8,0,9,10,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170300 : Forces 13 101 12 [1,2,0,8,0,9,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257915⟩, True.intro⟩, step257916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104866 : Forces 13 101 11 [1,2,0,8,0,9,10,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170300
  decide +kernel

theorem step104867 : Forces 13 101 11 [1,2,0,8,0,9,0,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53859 : Forces 13 101 10 [1,2,0,8,0,9,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step104863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104864⟩, True.intro⟩, step104865⟩, True.intro⟩, step104866⟩, True.intro⟩, step104867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104868 : Forces 13 101 11 [1,2,0,8,0,0,9,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104869 : Forces 13 101 11 [1,2,10,8,0,0,9,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257918 : Forces 13 101 13 [1,2,0,8,10,0,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257919 : Forces 13 101 13 [1,2,12,8,10,0,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432590 : Forces 13 101 16 [1,2,0,8,10,12,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432591 : Forces 13 101 16 [1,2,15,8,10,12,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432592 : Forces 13 101 16 [1,2,0,8,10,12,9,5,15,6,7,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step404778 : Forces 13 101 15 [1,2,0,8,10,12,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step432590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350830 : Forces 13 101 14 [1,2,0,8,10,12,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step404778
  decide +kernel

theorem step257920 : Forces 13 101 13 [1,2,0,8,10,12,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350830
  decide +kernel

theorem step257921 : Forces 13 101 13 [1,2,0,8,10,0,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170301 : Forces 13 101 12 [1,2,0,8,10,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257919⟩, True.intro⟩, True.intro⟩, step257920⟩, True.intro⟩, True.intro⟩, step257921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104870 : Forces 13 101 11 [1,2,0,8,10,0,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170301
  decide +kernel

theorem step257922 : Forces 13 101 13 [1,2,0,8,0,10,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257923 : Forces 13 101 13 [1,2,12,8,0,10,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432593 : Forces 13 101 16 [1,2,0,8,12,10,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432594 : Forces 13 101 16 [1,2,15,8,12,10,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432595 : Forces 13 101 16 [1,2,0,8,12,10,9,5,15,6,7,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step404779 : Forces 13 101 15 [1,2,0,8,12,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step432593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350831 : Forces 13 101 14 [1,2,0,8,12,10,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step404779
  decide +kernel

theorem step257924 : Forces 13 101 13 [1,2,0,8,12,10,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350831
  decide +kernel

theorem step257925 : Forces 13 101 13 [1,2,0,8,0,10,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170302 : Forces 13 101 12 [1,2,0,8,0,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257923⟩, True.intro⟩, step257924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104871 : Forces 13 101 11 [1,2,0,8,0,10,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170302
  decide +kernel

theorem step104872 : Forces 13 101 11 [1,2,0,8,0,0,9,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53860 : Forces 13 101 10 [1,2,0,8,0,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step104868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104869⟩, True.intro⟩, step104870⟩, step104871⟩, True.intro⟩, True.intro⟩, step104872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53861 : Forces 13 101 10 [1,2,0,8,0,0,0,5,9,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24064 : Forces 13 101 9 [1,2,0,8,0,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step53856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53857⟩, True.intro⟩, step53858⟩, step53859⟩, step53860⟩, True.intro⟩, step53861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53862 : Forces 13 101 10 [1,2,0,0,8,0,0,5,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step53863 : Forces 13 101 10 [1,2,9,0,8,0,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53864 : Forces 13 101 10 [1,2,0,9,8,0,0,5,0,6,7,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step53865 : Forces 13 101 10 [1,2,0,0,8,9,0,5,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step104873 : Forces 13 101 11 [1,2,0,0,8,0,9,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104874 : Forces 13 101 11 [1,2,10,0,8,0,9,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257926 : Forces 13 101 13 [1,2,0,10,8,0,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257927 : Forces 13 101 13 [1,2,12,10,8,0,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432596 : Forces 13 101 16 [1,2,0,10,8,12,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432597 : Forces 13 101 16 [1,2,15,10,8,12,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432598 : Forces 13 101 16 [1,2,0,10,8,12,9,5,15,6,7,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step404780 : Forces 13 101 15 [1,2,0,10,8,12,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step432596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350832 : Forces 13 101 14 [1,2,0,10,8,12,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step404780
  decide +kernel

theorem step257928 : Forces 13 101 13 [1,2,0,10,8,12,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350832
  decide +kernel

theorem step257929 : Forces 13 101 13 [1,2,0,10,8,0,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170303 : Forces 13 101 12 [1,2,0,10,8,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257927⟩, True.intro⟩, True.intro⟩, step257928⟩, True.intro⟩, True.intro⟩, step257929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104875 : Forces 13 101 11 [1,2,0,10,8,0,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170303
  decide +kernel

theorem step257930 : Forces 13 101 13 [1,2,0,0,8,10,9,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step257931 : Forces 13 101 13 [1,2,12,0,8,10,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432599 : Forces 13 101 16 [1,2,0,12,8,10,9,5,0,6,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432600 : Forces 13 101 16 [1,2,15,12,8,10,9,5,0,6,7,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432601 : Forces 13 101 16 [1,2,0,12,8,10,9,5,15,6,7,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step404781 : Forces 13 101 15 [1,2,0,12,8,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step432599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350833 : Forces 13 101 14 [1,2,0,12,8,10,9,5,0,6,7,4] [] Required := by
  refine advance 6 8 ?_ step404781
  decide +kernel

theorem step257932 : Forces 13 101 13 [1,2,0,12,8,10,9,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350833
  decide +kernel

theorem step257933 : Forces 13 101 13 [1,2,0,0,8,10,9,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170304 : Forces 13 101 12 [1,2,0,0,8,10,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257931⟩, step257932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104876 : Forces 13 101 11 [1,2,0,0,8,10,9,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170304
  decide +kernel

theorem step104877 : Forces 13 101 11 [1,2,0,0,8,0,9,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53866 : Forces 13 101 10 [1,2,0,0,8,0,9,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step104873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104874⟩, step104875⟩, True.intro⟩, step104876⟩, True.intro⟩, True.intro⟩, step104877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53867 : Forces 13 101 10 [1,2,0,0,8,0,0,5,9,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24065 : Forces 13 101 9 [1,2,0,0,8,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step53862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53863⟩, step53864⟩, True.intro⟩, step53865⟩, step53866⟩, True.intro⟩, step53867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53868 : Forces 13 101 10 [1,2,0,0,0,8,0,5,0,6,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step53869 : Forces 13 101 10 [1,2,9,0,0,8,0,5,0,6,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104878 : Forces 13 101 11 [1,2,0,9,0,8,0,5,0,6,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104879 : Forces 13 101 11 [1,2,10,9,0,8,0,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step257934 : Forces 13 101 13 [1,2,0,9,10,8,0,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step257935 : Forces 13 101 13 [1,2,12,9,10,8,0,5,0,6,7,4] [] Required := by
  refine priced 5 [(1,p 0x1525282239cc),(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step257936 : Forces 13 101 13 [1,2,0,9,10,8,12,5,0,6,7,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step257937 : Forces 13 101 13 [1,2,0,9,10,8,0,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170305 : Forces 13 101 12 [1,2,0,9,10,8,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257936⟩, True.intro⟩, step257937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104880 : Forces 13 101 11 [1,2,0,9,10,8,0,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170305
  decide +kernel

theorem step257938 : Forces 13 101 13 [1,2,0,9,0,8,10,5,0,6,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257939 : Forces 13 101 13 [1,2,12,9,0,8,10,5,0,6,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404782 : Forces 13 101 15 [1,2,0,9,12,8,10,5,0,6,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404783 : Forces 13 101 15 [1,2,14,9,12,8,10,5,0,6,7,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404784 : Forces 13 101 15 [1,2,0,9,12,8,10,5,14,6,7,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step350834 : Forces 13 101 14 [1,2,0,9,12,8,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step404782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257940 : Forces 13 101 13 [1,2,0,9,12,8,10,5,0,6,7,4] [] Required := by
  refine advance 9 11 ?_ step350834
  decide +kernel

theorem step257941 : Forces 13 101 13 [1,2,0,9,0,8,10,5,12,6,7,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170306 : Forces 13 101 12 [1,2,0,9,0,8,10,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step257938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257939⟩, True.intro⟩, step257940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104881 : Forces 13 101 11 [1,2,0,9,0,8,10,5,0,6,7,4] [] Required := by
  refine advance 10 12 ?_ step170306
  decide +kernel

theorem step104882 : Forces 13 101 11 [1,2,0,9,0,8,0,5,10,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53870 : Forces 13 101 10 [1,2,0,9,0,8,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step104878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104879⟩, True.intro⟩, step104880⟩, True.intro⟩, step104881⟩, True.intro⟩, step104882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53871 : Forces 13 101 10 [1,2,0,0,9,8,0,5,0,6,7,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step53872 : Forces 13 101 10 [1,2,0,0,0,8,9,5,0,6,7,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step53873 : Forces 13 101 10 [1,2,0,0,0,8,0,5,9,6,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24066 : Forces 13 101 9 [1,2,0,0,0,8,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step53868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53869⟩, step53870⟩, step53871⟩, True.intro⟩, step53872⟩, True.intro⟩, step53873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24067 : Forces 13 101 9 [1,2,0,0,0,0,8,5,0,6,7,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step24068 : Forces 13 101 9 [1,2,0,0,0,0,0,5,8,6,7,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step10932 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,6,7,4] [] Required := by
  refine splitGap ?_ step24062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24063⟩, step24064⟩, step24065⟩, step24066⟩, step24067⟩, True.intro⟩, step24068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10933 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step10934 : Forces 13 101 8 [1,2,7,0,0,0,0,5,0,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

end Pure13L101
