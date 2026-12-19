import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38443 : Forces 13 101 9 [1,5,0,0,0,0,3,7,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step80618 : Forces 13 101 10 [1,5,8,0,0,0,3,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step80619 : Forces 13 101 10 [1,5,8,9,0,0,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step218907 : Forces 13 101 12 [1,5,8,0,9,0,3,7,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218908 : Forces 13 101 12 [1,5,8,11,9,0,3,7,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218909 : Forces 13 101 12 [1,5,8,0,9,11,3,7,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step218910 : Forces 13 101 12 [1,5,8,0,9,0,3,7,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step218911 : Forces 13 101 12 [1,5,8,0,9,0,3,7,0,4,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step141251 : Forces 13 101 11 [1,5,8,0,9,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step218907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218908⟩, True.intro⟩, step218909⟩, True.intro⟩, True.intro⟩, step218910⟩, True.intro⟩, step218911⟩, True.intro⟩
  decide +kernel

theorem step80620 : Forces 13 101 10 [1,5,8,0,9,0,3,7,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step141251
  decide +kernel

theorem step80621 : Forces 13 101 10 [1,5,8,0,0,9,3,7,0,4,0,2] [] Required := by
  refine priced 10008 [(74,p 0x3262d464c4a0624e31262a89041882084102),(220,p 0x3262d454a4a0524e25262258841842082102),(956,p 0x19316a2a4a5025271e58841842082102),(147,p 0xc98b51525281e58841842082102),(956,p 0x3262d45494a07922106)] ?_
  decide +kernel

theorem step80622 : Forces 13 101 10 [1,5,8,0,0,0,3,7,9,4,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step80623 : Forces 13 101 10 [1,5,8,0,0,0,3,7,0,4,9,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step38444 : Forces 13 101 9 [1,5,8,0,0,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step80618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80619⟩, step80620⟩, step80621⟩, True.intro⟩, True.intro⟩, step80622⟩, True.intro⟩, step80623⟩, True.intro⟩
  decide +kernel

theorem step80624 : Forces 13 101 10 [1,5,0,8,0,0,3,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step80625 : Forces 13 101 10 [1,5,9,8,0,0,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(161,p 0x3262d464a4a0524e4d11ca40a51852882942),(323,p 0x3262d464a4a0524e44f14a40a51852882942),(806,p 0x64c5a8a94940949c89e2948),(968,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step218912 : Forces 13 101 12 [1,5,0,8,9,0,3,7,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218913 : Forces 13 101 12 [1,5,11,8,9,0,3,7,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step218914 : Forces 13 101 12 [1,5,0,8,9,11,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step218915 : Forces 13 101 12 [1,5,0,8,9,0,3,7,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step218916 : Forces 13 101 12 [1,5,0,8,9,0,3,7,0,4,11,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step141252 : Forces 13 101 11 [1,5,0,8,9,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step218912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218913⟩, True.intro⟩, True.intro⟩, step218914⟩, True.intro⟩, True.intro⟩, step218915⟩, True.intro⟩, step218916⟩, True.intro⟩
  decide +kernel

theorem step80626 : Forces 13 101 10 [1,5,0,8,9,0,3,7,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step141252
  decide +kernel

theorem step218917 : Forces 13 101 12 [1,5,0,8,0,9,3,7,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step218918 : Forces 13 101 12 [1,5,11,8,0,9,3,7,0,4,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step218919 : Forces 13 101 12 [1,5,0,8,11,9,3,7,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step218920 : Forces 13 101 12 [1,5,0,8,0,9,3,7,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step421547 : Forces 13 101 15 [1,5,0,8,0,9,3,7,0,4,11,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step421548 : Forces 13 101 15 [1,5,14,8,0,9,3,7,0,4,11,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step447481 : Forces 13 101 17 [1,5,0,8,14,9,3,7,0,4,11,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447482 : Forces 13 101 17 [1,5,16,8,14,9,3,7,0,4,11,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step447483 : Forces 13 101 17 [1,5,0,8,14,9,3,7,16,4,11,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step439945 : Forces 13 101 16 [1,5,0,8,14,9,3,7,0,4,11,2] [] Required := by
  refine splitGap ?_ step447481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421549 : Forces 13 101 15 [1,5,0,8,14,9,3,7,0,4,11,2] [] Required := by
  refine advance 9 11 ?_ step439945
  decide +kernel

theorem step421550 : Forces 13 101 15 [1,5,0,8,0,9,3,7,14,4,11,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step383067 : Forces 13 101 14 [1,5,0,8,0,9,3,7,0,4,11,2] [] Required := by
  refine splitGap ?_ step421547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421548⟩, True.intro⟩, step421549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312007 : Forces 13 101 13 [1,5,0,8,0,9,3,7,0,4,11,2] [] Required := by
  refine advance 10 12 ?_ step383067
  decide +kernel

theorem step218921 : Forces 13 101 12 [1,5,0,8,0,9,3,7,0,4,11,2] [] Required := by
  refine advance 5 7 ?_ step312007
  decide +kernel

theorem step141253 : Forces 13 101 11 [1,5,0,8,0,9,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step218917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218918⟩, True.intro⟩, step218919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218920⟩, True.intro⟩, step218921⟩, True.intro⟩
  decide +kernel

theorem step80627 : Forces 13 101 10 [1,5,0,8,0,9,3,7,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step141253
  decide +kernel

theorem step80628 : Forces 13 101 10 [1,5,0,8,0,0,3,7,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step312008 : Forces 13 101 13 [1,5,0,8,0,0,3,7,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step312009 : Forces 13 101 13 [1,5,12,8,0,0,3,7,0,4,9,2] [] Required := by
  refine priced 2 [(1,p 0xa4a47962948)] ?_
  decide +kernel

theorem step421551 : Forces 13 101 15 [1,5,0,8,12,0,3,7,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421552 : Forces 13 101 15 [1,5,14,8,12,0,3,7,0,4,9,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step447484 : Forces 13 101 17 [1,5,0,8,12,14,3,7,0,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447485 : Forces 13 101 17 [1,5,16,8,12,14,3,7,0,4,9,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step447486 : Forces 13 101 17 [1,5,0,8,12,14,3,7,16,4,9,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step439946 : Forces 13 101 16 [1,5,0,8,12,14,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step447484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421553 : Forces 13 101 15 [1,5,0,8,12,14,3,7,0,4,9,2] [] Required := by
  refine advance 9 12 ?_ step439946
  decide +kernel

theorem step421554 : Forces 13 101 15 [1,5,0,8,12,0,3,7,14,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step383068 : Forces 13 101 14 [1,5,0,8,12,0,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step421551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421552⟩, True.intro⟩, True.intro⟩, step421553⟩, True.intro⟩, True.intro⟩, step421554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312010 : Forces 13 101 13 [1,5,0,8,12,0,3,7,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step383068
  decide +kernel

theorem step312011 : Forces 13 101 13 [1,5,0,8,0,12,3,7,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step312012 : Forces 13 101 13 [1,5,0,8,0,0,3,7,12,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step218922 : Forces 13 101 12 [1,5,0,8,0,0,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step312008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312009⟩, True.intro⟩, step312010⟩, step312011⟩, True.intro⟩, True.intro⟩, step312012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141254 : Forces 13 101 11 [1,5,0,8,0,0,3,7,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step218922
  decide +kernel

theorem step80629 : Forces 13 101 10 [1,5,0,8,0,0,3,7,0,4,9,2] [] Required := by
  refine advance 6 8 ?_ step141254
  decide +kernel

theorem step38445 : Forces 13 101 9 [1,5,0,8,0,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step80624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80625⟩, True.intro⟩, step80626⟩, step80627⟩, True.intro⟩, True.intro⟩, step80628⟩, True.intro⟩, step80629⟩, True.intro⟩
  decide +kernel

theorem step80630 : Forces 13 101 10 [1,5,0,0,8,0,3,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218923 : Forces 13 101 12 [1,5,9,0,8,0,3,7,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step218924 : Forces 13 101 12 [1,5,9,11,8,0,3,7,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step218925 : Forces 13 101 12 [1,5,9,0,8,11,3,7,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218926 : Forces 13 101 12 [1,5,9,0,8,0,3,7,11,4,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step218927 : Forces 13 101 12 [1,5,9,0,8,0,3,7,0,4,11,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step141255 : Forces 13 101 11 [1,5,9,0,8,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step218923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218924⟩, True.intro⟩, step218925⟩, True.intro⟩, True.intro⟩, step218926⟩, True.intro⟩, step218927⟩, True.intro⟩
  decide +kernel

theorem step80631 : Forces 13 101 10 [1,5,9,0,8,0,3,7,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step141255
  decide +kernel

theorem step218928 : Forces 13 101 12 [1,5,0,9,8,0,3,7,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step218929 : Forces 13 101 12 [1,5,11,9,8,0,3,7,0,4,0,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step218930 : Forces 13 101 12 [1,5,0,9,8,11,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step218931 : Forces 13 101 12 [1,5,0,9,8,0,3,7,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step218932 : Forces 13 101 12 [1,5,0,9,8,0,3,7,0,4,11,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step141256 : Forces 13 101 11 [1,5,0,9,8,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step218928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218929⟩, True.intro⟩, True.intro⟩, step218930⟩, True.intro⟩, True.intro⟩, step218931⟩, True.intro⟩, step218932⟩, True.intro⟩
  decide +kernel

theorem step80632 : Forces 13 101 10 [1,5,0,9,8,0,3,7,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step141256
  decide +kernel

theorem step80633 : Forces 13 101 10 [1,5,0,0,8,9,3,7,0,4,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step80634 : Forces 13 101 10 [1,5,0,0,8,0,3,7,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step312013 : Forces 13 101 13 [1,5,0,0,8,0,3,7,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step421555 : Forces 13 101 15 [1,5,12,0,8,0,3,7,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447487 : Forces 13 101 17 [1,5,12,14,8,0,3,7,0,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447488 : Forces 13 101 17 [1,5,12,14,8,16,3,7,0,4,9,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step447489 : Forces 13 101 17 [1,5,12,14,8,0,3,7,16,4,9,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step439947 : Forces 13 101 16 [1,5,12,14,8,0,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step447487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447488⟩, True.intro⟩, True.intro⟩, step447489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421556 : Forces 13 101 15 [1,5,12,14,8,0,3,7,0,4,9,2] [] Required := by
  refine advance 9 12 ?_ step439947
  decide +kernel

theorem step421557 : Forces 13 101 15 [1,5,12,0,8,14,3,7,0,4,9,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step421558 : Forces 13 101 15 [1,5,12,0,8,0,3,7,14,4,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step383069 : Forces 13 101 14 [1,5,12,0,8,0,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step421555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421556⟩, True.intro⟩, step421557⟩, True.intro⟩, True.intro⟩, step421558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312014 : Forces 13 101 13 [1,5,12,0,8,0,3,7,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step383069
  decide +kernel

theorem step421559 : Forces 13 101 15 [1,5,0,12,8,0,3,7,0,4,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421560 : Forces 13 101 15 [1,5,14,12,8,0,3,7,0,4,9,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step447490 : Forces 13 101 17 [1,5,0,12,8,14,3,7,0,4,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447491 : Forces 13 101 17 [1,5,16,12,8,14,3,7,0,4,9,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step447492 : Forces 13 101 17 [1,5,0,12,8,14,3,7,16,4,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step439948 : Forces 13 101 16 [1,5,0,12,8,14,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step447490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421561 : Forces 13 101 15 [1,5,0,12,8,14,3,7,0,4,9,2] [] Required := by
  refine advance 9 12 ?_ step439948
  decide +kernel

theorem step421562 : Forces 13 101 15 [1,5,0,12,8,0,3,7,14,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step383070 : Forces 13 101 14 [1,5,0,12,8,0,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step421559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421560⟩, True.intro⟩, True.intro⟩, step421561⟩, True.intro⟩, True.intro⟩, step421562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312015 : Forces 13 101 13 [1,5,0,12,8,0,3,7,0,4,9,2] [] Required := by
  refine advance 9 11 ?_ step383070
  decide +kernel

theorem step312016 : Forces 13 101 13 [1,5,0,0,8,12,3,7,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step312017 : Forces 13 101 13 [1,5,0,0,8,0,3,7,12,4,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step218933 : Forces 13 101 12 [1,5,0,0,8,0,3,7,0,4,9,2] [] Required := by
  refine splitGap ?_ step312013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312014⟩, step312015⟩, True.intro⟩, step312016⟩, True.intro⟩, True.intro⟩, step312017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141257 : Forces 13 101 11 [1,5,0,0,8,0,3,7,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step218933
  decide +kernel

theorem step80635 : Forces 13 101 10 [1,5,0,0,8,0,3,7,0,4,9,2] [] Required := by
  refine advance 6 8 ?_ step141257
  decide +kernel

theorem step38446 : Forces 13 101 9 [1,5,0,0,8,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step80630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80631⟩, step80632⟩, True.intro⟩, step80633⟩, True.intro⟩, True.intro⟩, step80634⟩, True.intro⟩, step80635⟩, True.intro⟩
  decide +kernel

theorem step80636 : Forces 13 101 10 [1,5,0,0,0,8,3,7,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step80637 : Forces 13 101 10 [1,5,9,0,0,8,3,7,0,4,0,2] [] Required := by
  refine priced 10008 [(74,p 0x3262d464c4a0624e31262a89041882084102),(220,p 0x3262d454a4a0524e25262258841842082102),(956,p 0x19316a2a4a5025271e58841842082102),(147,p 0xc98b51525281e58841842082102),(956,p 0x3262d45494a07922106)] ?_
  decide +kernel

theorem step312018 : Forces 13 101 13 [1,5,0,9,0,8,3,7,0,4,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step312019 : Forces 13 101 13 [1,5,12,9,0,8,3,7,0,4,0,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step312020 : Forces 13 101 13 [1,5,0,9,12,8,3,7,0,4,0,2] [] Required := by
  refine priced 42 [(2,p 0x19316a326250312718930a4944a4844818840c2),(1,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step312021 : Forces 13 101 13 [1,5,0,9,0,8,3,7,12,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step312022 : Forces 13 101 13 [1,5,0,9,0,8,3,7,0,4,12,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step218934 : Forces 13 101 12 [1,5,0,9,0,8,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step312018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312019⟩, True.intro⟩, step312020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312021⟩, True.intro⟩, step312022⟩, True.intro⟩
  decide +kernel

theorem step141258 : Forces 13 101 11 [1,5,0,9,0,8,3,7,0,4,0,2] [] Required := by
  refine advance 5 7 ?_ step218934
  decide +kernel

theorem step80638 : Forces 13 101 10 [1,5,0,9,0,8,3,7,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step141258
  decide +kernel

theorem step80639 : Forces 13 101 10 [1,5,0,0,9,8,3,7,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step80640 : Forces 13 101 10 [1,5,0,0,0,8,3,7,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step80641 : Forces 13 101 10 [1,5,0,0,0,8,3,7,0,4,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38447 : Forces 13 101 9 [1,5,0,0,0,8,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step80636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80637⟩, step80638⟩, step80639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80640⟩, True.intro⟩, step80641⟩, True.intro⟩
  decide +kernel

theorem step38448 : Forces 13 101 9 [1,5,0,0,0,0,3,7,8,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step38449 : Forces 13 101 9 [1,5,0,0,0,0,3,7,0,4,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step17266 : Forces 13 101 8 [1,5,0,0,0,0,3,7,0,4,0,2] [] Required := by
  refine splitGap ?_ step38443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38444⟩, step38445⟩, step38446⟩, step38447⟩, True.intro⟩, True.intro⟩, step38448⟩, True.intro⟩, step38449⟩, True.intro⟩
  decide +kernel

theorem step17267 : Forces 13 101 8 [1,5,0,0,0,0,3,0,7,4,0,2] [] Required := by
  refine priced 10001 [(870,p 0xc98b50c5a4a9483913cf2c418820c2),(217,p 0xc98b50c5a4a9483913cd2c418820c2),(326,p 0xc98b50c5a4a92838f3cb24318818c2),(109,p 0xc98b50c5a4990838f3cb24318818c2),(217,p 0x64c5a8890838f3c91c318818c2)] ?_
  decide +kernel

theorem step38450 : Forces 13 101 9 [1,5,0,0,0,0,3,0,0,4,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step38451 : Forces 13 101 9 [1,5,8,0,0,0,3,0,0,4,7,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step141259 : Forces 13 101 11 [1,5,0,8,0,0,3,0,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step141260 : Forces 13 101 11 [1,5,10,8,0,0,3,0,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c7962948)] ?_
  decide +kernel

theorem step312023 : Forces 13 101 13 [1,5,0,8,10,0,3,0,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312024 : Forces 13 101 13 [1,5,12,8,10,0,3,0,0,4,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421563 : Forces 13 101 15 [1,5,0,8,10,12,3,0,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step421564 : Forces 13 101 15 [1,5,14,8,10,12,3,0,0,4,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step421565 : Forces 13 101 15 [1,5,0,8,10,12,3,14,0,4,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421566 : Forces 13 101 15 [1,5,0,8,10,12,3,0,14,4,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step383071 : Forces 13 101 14 [1,5,0,8,10,12,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step421563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421565⟩, step421566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312025 : Forces 13 101 13 [1,5,0,8,10,12,3,0,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step383071
  decide +kernel

theorem step421567 : Forces 13 101 15 [1,5,0,8,10,0,3,12,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421568 : Forces 13 101 15 [1,5,14,8,10,0,3,12,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a4398c)] ?_
  decide +kernel

theorem step421569 : Forces 13 101 15 [1,5,0,8,10,14,3,12,0,4,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421570 : Forces 13 101 15 [1,5,0,8,10,0,3,12,14,4,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step383072 : Forces 13 101 14 [1,5,0,8,10,0,3,12,0,4,7,2] [] Required := by
  refine splitGap ?_ step421567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421568⟩, True.intro⟩, True.intro⟩, step421569⟩, True.intro⟩, True.intro⟩, step421570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312026 : Forces 13 101 13 [1,5,0,8,10,0,3,12,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step383072
  decide +kernel

theorem step421571 : Forces 13 101 15 [1,5,0,8,10,0,3,0,12,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step421572 : Forces 13 101 15 [1,5,14,8,10,0,3,0,12,4,7,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a)] ?_
  decide +kernel

theorem step439949 : Forces 13 101 16 [1,5,0,8,10,14,3,0,12,4,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439950 : Forces 13 101 16 [1,5,15,8,10,14,3,0,12,4,7,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step439951 : Forces 13 101 16 [1,5,0,8,10,14,3,15,12,4,7,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step421573 : Forces 13 101 15 [1,5,0,8,10,14,3,0,12,4,7,2] [] Required := by
  refine splitGap ?_ step439949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421574 : Forces 13 101 15 [1,5,0,8,10,0,3,14,12,4,7,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step383073 : Forces 13 101 14 [1,5,0,8,10,0,3,0,12,4,7,2] [] Required := by
  refine splitGap ?_ step421571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421572⟩, True.intro⟩, True.intro⟩, step421573⟩, True.intro⟩, step421574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312027 : Forces 13 101 13 [1,5,0,8,10,0,3,0,12,4,7,2] [] Required := by
  refine advance 9 12 ?_ step383073
  decide +kernel

theorem step218935 : Forces 13 101 12 [1,5,0,8,10,0,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step312023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312024⟩, True.intro⟩, True.intro⟩, step312025⟩, True.intro⟩, step312026⟩, step312027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141261 : Forces 13 101 11 [1,5,0,8,10,0,3,0,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step218935
  decide +kernel

theorem step141262 : Forces 13 101 11 [1,5,0,8,0,10,3,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step141263 : Forces 13 101 11 [1,5,0,8,0,0,3,10,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step141264 : Forces 13 101 11 [1,5,0,8,0,0,3,0,10,4,7,2] [] Required := by
  refine priced 4 [(1,p 0x44841c796294824318818c2),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step80642 : Forces 13 101 10 [1,5,0,8,0,0,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step141259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141260⟩, True.intro⟩, step141261⟩, step141262⟩, True.intro⟩, step141263⟩, step141264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38452 : Forces 13 101 9 [1,5,0,8,0,0,3,0,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step80642
  decide +kernel

theorem step141265 : Forces 13 101 11 [1,5,0,0,8,0,3,0,0,4,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141266 : Forces 13 101 11 [1,5,10,0,8,0,3,0,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0x2a89083873182108)] ?_
  decide +kernel

theorem step312028 : Forces 13 101 13 [1,5,0,10,8,0,3,0,0,4,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312029 : Forces 13 101 13 [1,5,12,10,8,0,3,0,0,4,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step312030 : Forces 13 101 13 [1,5,0,10,8,12,3,0,0,4,7,2] [] Required := by
  refine priced 10001 [(1667,p 0xaa2420e24318818c2),(3333,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step421575 : Forces 13 101 15 [1,5,0,10,8,0,3,12,0,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421576 : Forces 13 101 15 [1,5,14,10,8,0,3,12,0,4,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a4398c)] ?_
  decide +kernel

theorem step421577 : Forces 13 101 15 [1,5,0,10,8,14,3,12,0,4,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421578 : Forces 13 101 15 [1,5,0,10,8,0,3,12,14,4,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step383074 : Forces 13 101 14 [1,5,0,10,8,0,3,12,0,4,7,2] [] Required := by
  refine splitGap ?_ step421575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421576⟩, True.intro⟩, True.intro⟩, step421577⟩, True.intro⟩, True.intro⟩, step421578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312031 : Forces 13 101 13 [1,5,0,10,8,0,3,12,0,4,7,2] [] Required := by
  refine advance 9 12 ?_ step383074
  decide +kernel

theorem step421579 : Forces 13 101 15 [1,5,0,10,8,0,3,0,12,4,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step421580 : Forces 13 101 15 [1,5,14,10,8,0,3,0,12,4,7,2] [] Required := by
  refine priced 2 [(1,p 0x44841c398c)] ?_
  decide +kernel

theorem step421581 : Forces 13 101 15 [1,5,0,10,8,14,3,0,12,4,7,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step421582 : Forces 13 101 15 [1,5,0,10,8,0,3,14,12,4,7,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step383075 : Forces 13 101 14 [1,5,0,10,8,0,3,0,12,4,7,2] [] Required := by
  refine splitGap ?_ step421579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421580⟩, True.intro⟩, True.intro⟩, step421581⟩, True.intro⟩, step421582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312032 : Forces 13 101 13 [1,5,0,10,8,0,3,0,12,4,7,2] [] Required := by
  refine advance 9 12 ?_ step383075
  decide +kernel

theorem step218936 : Forces 13 101 12 [1,5,0,10,8,0,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step312028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312029⟩, True.intro⟩, True.intro⟩, step312030⟩, True.intro⟩, step312031⟩, step312032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141267 : Forces 13 101 11 [1,5,0,10,8,0,3,0,0,4,7,2] [] Required := by
  refine advance 9 11 ?_ step218936
  decide +kernel

theorem step141268 : Forces 13 101 11 [1,5,0,0,8,10,3,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step141269 : Forces 13 101 11 [1,5,0,0,8,0,3,10,0,4,7,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step141270 : Forces 13 101 11 [1,5,0,0,8,0,3,0,10,4,7,2] [] Required := by
  refine priced 10000 [(441,p 0x64c41c890628f2c518828c2),(1471,p 0x4c841c78e628b24318818c2),(147,p 0x890838f1cc51618c6),(882,p 0x2108)] ?_
  decide +kernel

theorem step80643 : Forces 13 101 10 [1,5,0,0,8,0,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step141265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141266⟩, step141267⟩, True.intro⟩, step141268⟩, True.intro⟩, step141269⟩, step141270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38453 : Forces 13 101 9 [1,5,0,0,8,0,3,0,0,4,7,2] [] Required := by
  refine advance 10 12 ?_ step80643
  decide +kernel

theorem step38454 : Forces 13 101 9 [1,5,0,0,0,8,3,0,0,4,7,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step38455 : Forces 13 101 9 [1,5,0,0,0,0,3,8,0,4,7,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38456 : Forces 13 101 9 [1,5,0,0,0,0,3,0,8,4,7,2] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step17268 : Forces 13 101 8 [1,5,0,0,0,0,3,0,0,4,7,2] [] Required := by
  refine splitGap ?_ step38450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38451⟩, step38452⟩, step38453⟩, step38454⟩, True.intro⟩, step38455⟩, step38456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
