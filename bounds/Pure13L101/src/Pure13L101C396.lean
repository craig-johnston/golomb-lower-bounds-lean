import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step111800 : Forces 13 101 11 [1,5,0,8,0,0,2,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179358 : Forces 13 101 12 [1,5,10,8,0,0,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step267224 : Forces 13 101 13 [1,5,10,8,11,0,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267225 : Forces 13 101 13 [1,5,10,8,11,12,2,0,9,0,4,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step267226 : Forces 13 101 13 [1,5,10,8,11,0,2,12,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step267227 : Forces 13 101 13 [1,5,10,8,11,0,2,0,9,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179359 : Forces 13 101 12 [1,5,10,8,11,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267225⟩, True.intro⟩, step267226⟩, True.intro⟩, step267227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267228 : Forces 13 101 13 [1,5,10,8,0,11,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step267229 : Forces 13 101 13 [1,5,10,8,12,11,2,0,9,0,4,3] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step267230 : Forces 13 101 13 [1,5,10,8,0,11,2,12,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step267231 : Forces 13 101 13 [1,5,10,8,0,11,2,0,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179360 : Forces 13 101 12 [1,5,10,8,0,11,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267229⟩, True.intro⟩, True.intro⟩, step267230⟩, True.intro⟩, step267231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267232 : Forces 13 101 13 [1,5,10,8,0,0,2,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step267233 : Forces 13 101 13 [1,5,10,8,12,0,2,11,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step267234 : Forces 13 101 13 [1,5,10,8,0,12,2,11,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1929491e2948),(1,p 0x314a1e2948),(1,p 0x314a162948)] ?_
  decide +kernel

theorem step267235 : Forces 13 101 13 [1,5,10,8,0,0,2,11,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179361 : Forces 13 101 12 [1,5,10,8,0,0,2,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step267232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267233⟩, step267234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179362 : Forces 13 101 12 [1,5,10,8,0,0,2,0,9,11,4,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step111801 : Forces 13 101 11 [1,5,10,8,0,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179359⟩, step179360⟩, True.intro⟩, step179361⟩, True.intro⟩, step179362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179363 : Forces 13 101 12 [1,5,0,8,10,0,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267236 : Forces 13 101 13 [1,5,11,8,10,0,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267237 : Forces 13 101 13 [1,5,11,8,10,12,2,0,9,0,4,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step356857 : Forces 13 101 14 [1,5,11,8,10,0,2,12,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step356858 : Forces 13 101 14 [1,5,11,8,10,13,2,12,9,0,4,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step356859 : Forces 13 101 14 [1,5,11,8,10,0,2,12,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step267238 : Forces 13 101 13 [1,5,11,8,10,0,2,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step356857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267239 : Forces 13 101 13 [1,5,11,8,10,0,2,0,9,12,4,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step179364 : Forces 13 101 12 [1,5,11,8,10,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267237⟩, True.intro⟩, step267238⟩, True.intro⟩, step267239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267240 : Forces 13 101 13 [1,5,0,8,10,11,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267241 : Forces 13 101 13 [1,5,12,8,10,11,2,0,9,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step267242 : Forces 13 101 13 [1,5,0,8,10,11,2,12,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step267243 : Forces 13 101 13 [1,5,0,8,10,11,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step179365 : Forces 13 101 12 [1,5,0,8,10,11,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267242⟩, True.intro⟩, step267243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267244 : Forces 13 101 13 [1,5,0,8,10,0,2,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step267245 : Forces 13 101 13 [1,5,12,8,10,0,2,11,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step267246 : Forces 13 101 13 [1,5,0,8,10,12,2,11,9,0,4,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step267247 : Forces 13 101 13 [1,5,0,8,10,0,2,11,9,12,4,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step179366 : Forces 13 101 12 [1,5,0,8,10,0,2,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step267244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267245⟩, True.intro⟩, True.intro⟩, step267246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179367 : Forces 13 101 12 [1,5,0,8,10,0,2,0,9,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step111802 : Forces 13 101 11 [1,5,0,8,10,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179364⟩, True.intro⟩, True.intro⟩, step179365⟩, True.intro⟩, step179366⟩, True.intro⟩, step179367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179368 : Forces 13 101 12 [1,5,0,8,0,10,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step356860 : Forces 13 101 14 [1,5,11,8,0,10,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step356861 : Forces 13 101 14 [1,5,11,8,13,10,2,0,9,0,4,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step356862 : Forces 13 101 14 [1,5,11,8,0,10,2,13,9,0,4,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step356863 : Forces 13 101 14 [1,5,11,8,0,10,2,0,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step267248 : Forces 13 101 13 [1,5,11,8,0,10,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step356860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356861⟩, True.intro⟩, True.intro⟩, step356862⟩, True.intro⟩, step356863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179369 : Forces 13 101 12 [1,5,11,8,0,10,2,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267248
  decide +kernel

theorem step356864 : Forces 13 101 14 [1,5,0,8,11,10,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356865 : Forces 13 101 14 [1,5,13,8,11,10,2,0,9,0,4,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step407830 : Forces 13 101 15 [1,5,0,8,11,10,2,13,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407831 : Forces 13 101 15 [1,5,14,8,11,10,2,13,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step407832 : Forces 13 101 15 [1,5,0,8,11,10,2,13,9,14,4,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step356866 : Forces 13 101 14 [1,5,0,8,11,10,2,13,9,0,4,3] [] Required := by
  refine splitGap ?_ step407830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356867 : Forces 13 101 14 [1,5,0,8,11,10,2,0,9,13,4,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step267249 : Forces 13 101 13 [1,5,0,8,11,10,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step356864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356866⟩, True.intro⟩, step356867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179370 : Forces 13 101 12 [1,5,0,8,11,10,2,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267249
  decide +kernel

theorem step407833 : Forces 13 101 15 [1,5,0,8,0,10,2,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407834 : Forces 13 101 15 [1,5,14,8,0,10,2,11,9,0,4,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step407835 : Forces 13 101 15 [1,5,0,8,14,10,2,11,9,0,4,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step407836 : Forces 13 101 15 [1,5,0,8,0,10,2,11,9,14,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step356868 : Forces 13 101 14 [1,5,0,8,0,10,2,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step407833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407834⟩, True.intro⟩, step407835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267250 : Forces 13 101 13 [1,5,0,8,0,10,2,11,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step356868
  decide +kernel

theorem step179371 : Forces 13 101 12 [1,5,0,8,0,10,2,11,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267250
  decide +kernel

theorem step356869 : Forces 13 101 14 [1,5,0,8,0,10,2,0,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356870 : Forces 13 101 14 [1,5,13,8,0,10,2,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step407837 : Forces 13 101 15 [1,5,0,8,13,10,2,0,9,11,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step407838 : Forces 13 101 15 [1,5,14,8,13,10,2,0,9,11,4,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step407839 : Forces 13 101 15 [1,5,0,8,13,10,2,14,9,11,4,3] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step356871 : Forces 13 101 14 [1,5,0,8,13,10,2,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step407837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356872 : Forces 13 101 14 [1,5,0,8,0,10,2,13,9,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step267251 : Forces 13 101 13 [1,5,0,8,0,10,2,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step356869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356870⟩, True.intro⟩, step356871⟩, True.intro⟩, True.intro⟩, step356872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179372 : Forces 13 101 12 [1,5,0,8,0,10,2,0,9,11,4,3] [] Required := by
  refine advance 5 7 ?_ step267251
  decide +kernel

theorem step111803 : Forces 13 101 11 [1,5,0,8,0,10,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179369⟩, True.intro⟩, step179370⟩, True.intro⟩, True.intro⟩, step179371⟩, True.intro⟩, step179372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179373 : Forces 13 101 12 [1,5,0,8,0,0,2,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step179374 : Forces 13 101 12 [1,5,11,8,0,0,2,10,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step179375 : Forces 13 101 12 [1,5,0,8,11,0,2,10,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step407840 : Forces 13 101 15 [1,5,0,8,0,11,2,10,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407841 : Forces 13 101 15 [1,5,14,8,0,11,2,10,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step433749 : Forces 13 101 16 [1,5,0,8,14,11,2,10,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433750 : Forces 13 101 16 [1,5,15,8,14,11,2,10,9,0,4,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step433751 : Forces 13 101 16 [1,5,0,8,14,11,2,10,9,15,4,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step407842 : Forces 13 101 15 [1,5,0,8,14,11,2,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step433749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407843 : Forces 13 101 15 [1,5,0,8,0,11,2,10,9,14,4,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step356873 : Forces 13 101 14 [1,5,0,8,0,11,2,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step407840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407841⟩, True.intro⟩, step407842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267252 : Forces 13 101 13 [1,5,0,8,0,11,2,10,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step356873
  decide +kernel

theorem step179376 : Forces 13 101 12 [1,5,0,8,0,11,2,10,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267252
  decide +kernel

theorem step179377 : Forces 13 101 12 [1,5,0,8,0,0,2,10,9,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111804 : Forces 13 101 11 [1,5,0,8,0,0,2,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step179373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179374⟩, True.intro⟩, step179375⟩, step179376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179378 : Forces 13 101 12 [1,5,0,8,0,0,2,0,9,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179379 : Forces 13 101 12 [1,5,11,8,0,0,2,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step179380 : Forces 13 101 12 [1,5,0,8,11,0,2,0,9,10,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step267253 : Forces 13 101 13 [1,5,0,8,0,11,2,0,9,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step267254 : Forces 13 101 13 [1,5,12,8,0,11,2,0,9,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267255 : Forces 13 101 13 [1,5,0,8,12,11,2,0,9,10,4,3] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step267256 : Forces 13 101 13 [1,5,0,8,0,11,2,12,9,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step179381 : Forces 13 101 12 [1,5,0,8,0,11,2,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step267253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267254⟩, True.intro⟩, step267255⟩, True.intro⟩, True.intro⟩, step267256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179382 : Forces 13 101 12 [1,5,0,8,0,0,2,11,9,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111805 : Forces 13 101 11 [1,5,0,8,0,0,2,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step179378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179379⟩, True.intro⟩, step179380⟩, step179381⟩, True.intro⟩, step179382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59413 : Forces 13 101 10 [1,5,0,8,0,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step111800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111801⟩, True.intro⟩, step111802⟩, step111803⟩, True.intro⟩, step111804⟩, True.intro⟩, step111805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111806 : Forces 13 101 11 [1,5,0,8,0,0,2,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111807 : Forces 13 101 11 [1,5,10,8,0,0,2,0,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step179383 : Forces 13 101 12 [1,5,0,8,10,0,2,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179384 : Forces 13 101 12 [1,5,11,8,10,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step179385 : Forces 13 101 12 [1,5,0,8,10,11,2,0,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179386 : Forces 13 101 12 [1,5,0,8,10,0,2,11,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step267257 : Forces 13 101 13 [1,5,0,8,10,0,2,0,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267258 : Forces 13 101 13 [1,5,12,8,10,0,2,0,11,9,4,3] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step267259 : Forces 13 101 13 [1,5,0,8,10,12,2,0,11,9,4,3] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step267260 : Forces 13 101 13 [1,5,0,8,10,0,2,12,11,9,4,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step179387 : Forces 13 101 12 [1,5,0,8,10,0,2,0,11,9,4,3] [] Required := by
  refine splitGap ?_ step267257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267258⟩, True.intro⟩, True.intro⟩, step267259⟩, True.intro⟩, step267260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111808 : Forces 13 101 11 [1,5,0,8,10,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step179383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179384⟩, True.intro⟩, True.intro⟩, step179385⟩, True.intro⟩, step179386⟩, step179387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179388 : Forces 13 101 12 [1,5,0,8,0,10,2,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step179389 : Forces 13 101 12 [1,5,11,8,0,10,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407844 : Forces 13 101 15 [1,5,0,8,11,10,2,0,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step407845 : Forces 13 101 15 [1,5,14,8,11,10,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step407846 : Forces 13 101 15 [1,5,0,8,11,10,2,14,0,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step407847 : Forces 13 101 15 [1,5,0,8,11,10,2,0,14,9,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step356874 : Forces 13 101 14 [1,5,0,8,11,10,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step407844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407846⟩, step407847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267261 : Forces 13 101 13 [1,5,0,8,11,10,2,0,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step356874
  decide +kernel

theorem step179390 : Forces 13 101 12 [1,5,0,8,11,10,2,0,0,9,4,3] [] Required := by
  refine advance 5 7 ?_ step267261
  decide +kernel

theorem step179391 : Forces 13 101 12 [1,5,0,8,0,10,2,11,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step407848 : Forces 13 101 15 [1,5,0,8,0,10,2,0,11,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step407849 : Forces 13 101 15 [1,5,14,8,0,10,2,0,11,9,4,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step407850 : Forces 13 101 15 [1,5,0,8,14,10,2,0,11,9,4,3] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step407851 : Forces 13 101 15 [1,5,0,8,0,10,2,14,11,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step356875 : Forces 13 101 14 [1,5,0,8,0,10,2,0,11,9,4,3] [] Required := by
  refine splitGap ?_ step407848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407849⟩, True.intro⟩, step407850⟩, True.intro⟩, True.intro⟩, step407851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267262 : Forces 13 101 13 [1,5,0,8,0,10,2,0,11,9,4,3] [] Required := by
  refine advance 9 11 ?_ step356875
  decide +kernel

theorem step179392 : Forces 13 101 12 [1,5,0,8,0,10,2,0,11,9,4,3] [] Required := by
  refine advance 5 7 ?_ step267262
  decide +kernel

theorem step111809 : Forces 13 101 11 [1,5,0,8,0,10,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step179388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179389⟩, True.intro⟩, step179390⟩, True.intro⟩, True.intro⟩, step179391⟩, step179392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179393 : Forces 13 101 12 [1,5,0,8,0,0,2,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step179394 : Forces 13 101 12 [1,5,11,8,0,0,2,10,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407852 : Forces 13 101 15 [1,5,0,8,11,0,2,10,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407853 : Forces 13 101 15 [1,5,14,8,11,0,2,10,0,9,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step407854 : Forces 13 101 15 [1,5,0,8,11,14,2,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407855 : Forces 13 101 15 [1,5,0,8,11,0,2,10,14,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step356876 : Forces 13 101 14 [1,5,0,8,11,0,2,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step407852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407853⟩, True.intro⟩, True.intro⟩, step407854⟩, True.intro⟩, True.intro⟩, step407855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267263 : Forces 13 101 13 [1,5,0,8,11,0,2,10,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step356876
  decide +kernel

theorem step179395 : Forces 13 101 12 [1,5,0,8,11,0,2,10,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step267263
  decide +kernel

theorem step179396 : Forces 13 101 12 [1,5,0,8,0,11,2,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179397 : Forces 13 101 12 [1,5,0,8,0,0,2,10,11,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111810 : Forces 13 101 11 [1,5,0,8,0,0,2,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step179393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179394⟩, True.intro⟩, step179395⟩, step179396⟩, True.intro⟩, True.intro⟩, step179397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179398 : Forces 13 101 12 [1,5,0,8,0,0,2,0,10,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179399 : Forces 13 101 12 [1,5,11,8,0,0,2,0,10,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step179400 : Forces 13 101 12 [1,5,0,8,11,0,2,0,10,9,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step179401 : Forces 13 101 12 [1,5,0,8,0,11,2,0,10,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179402 : Forces 13 101 12 [1,5,0,8,0,0,2,11,10,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step111811 : Forces 13 101 11 [1,5,0,8,0,0,2,0,10,9,4,3] [] Required := by
  refine splitGap ?_ step179398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179399⟩, True.intro⟩, step179400⟩, step179401⟩, True.intro⟩, step179402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59414 : Forces 13 101 10 [1,5,0,8,0,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step111806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111807⟩, True.intro⟩, step111808⟩, step111809⟩, True.intro⟩, step111810⟩, step111811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59415 : Forces 13 101 10 [1,5,0,0,8,0,2,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111812 : Forces 13 101 11 [1,5,9,0,8,0,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111813 : Forces 13 101 11 [1,5,9,10,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step179403 : Forces 13 101 12 [1,5,9,0,8,10,2,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step179404 : Forces 13 101 12 [1,5,9,11,8,10,2,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step179405 : Forces 13 101 12 [1,5,9,0,8,10,2,11,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step356877 : Forces 13 101 14 [1,5,9,0,8,10,2,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step356878 : Forces 13 101 14 [1,5,9,13,8,10,2,0,11,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step356879 : Forces 13 101 14 [1,5,9,0,8,10,2,13,11,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step356880 : Forces 13 101 14 [1,5,9,0,8,10,2,0,11,13,4,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step267264 : Forces 13 101 13 [1,5,9,0,8,10,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step356877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356879⟩, True.intro⟩, step356880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179406 : Forces 13 101 12 [1,5,9,0,8,10,2,0,11,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267264
  decide +kernel

theorem step179407 : Forces 13 101 12 [1,5,9,0,8,10,2,0,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step111814 : Forces 13 101 11 [1,5,9,0,8,10,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step179403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179405⟩, step179406⟩, step179407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179408 : Forces 13 101 12 [1,5,9,0,8,0,2,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step356881 : Forces 13 101 14 [1,5,9,11,8,0,2,10,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356882 : Forces 13 101 14 [1,5,9,11,8,13,2,10,0,0,4,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step356883 : Forces 13 101 14 [1,5,9,11,8,0,2,10,13,0,4,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step356884 : Forces 13 101 14 [1,5,9,11,8,0,2,10,0,13,4,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step267265 : Forces 13 101 13 [1,5,9,11,8,0,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step356881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356882⟩, True.intro⟩, True.intro⟩, step356883⟩, step356884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179409 : Forces 13 101 12 [1,5,9,11,8,0,2,10,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267265
  decide +kernel

theorem step179410 : Forces 13 101 12 [1,5,9,0,8,11,2,10,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a02908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step356885 : Forces 13 101 14 [1,5,9,0,8,0,2,10,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356886 : Forces 13 101 14 [1,5,9,13,8,0,2,10,11,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step356887 : Forces 13 101 14 [1,5,9,0,8,13,2,10,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step445056 : Forces 13 101 17 [1,5,9,0,8,0,2,10,11,13,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445057 : Forces 13 101 17 [1,5,9,16,8,0,2,10,11,13,4,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step445058 : Forces 13 101 17 [1,5,9,0,8,16,2,10,11,13,4,3] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step433752 : Forces 13 101 16 [1,5,9,0,8,0,2,10,11,13,4,3] [] Required := by
  refine splitGap ?_ step445056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445057⟩, True.intro⟩, step445058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407856 : Forces 13 101 15 [1,5,9,0,8,0,2,10,11,13,4,3] [] Required := by
  refine advance 0 3 ?_ step433752
  decide +kernel

theorem step356888 : Forces 13 101 14 [1,5,9,0,8,0,2,10,11,13,4,3] [] Required := by
  refine advance 1 3 ?_ step407856
  decide +kernel

theorem step267266 : Forces 13 101 13 [1,5,9,0,8,0,2,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step356885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356886⟩, True.intro⟩, step356887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179411 : Forces 13 101 12 [1,5,9,0,8,0,2,10,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267266
  decide +kernel

theorem step179412 : Forces 13 101 12 [1,5,9,0,8,0,2,10,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111815 : Forces 13 101 11 [1,5,9,0,8,0,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step179408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179409⟩, True.intro⟩, step179410⟩, True.intro⟩, True.intro⟩, step179411⟩, step179412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179413 : Forces 13 101 12 [1,5,9,0,8,0,2,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267267 : Forces 13 101 13 [1,5,9,11,8,0,2,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267268 : Forces 13 101 13 [1,5,9,11,8,12,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step267269 : Forces 13 101 13 [1,5,9,11,8,0,2,12,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267270 : Forces 13 101 13 [1,5,9,11,8,0,2,0,10,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179414 : Forces 13 101 12 [1,5,9,11,8,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step267267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267268⟩, True.intro⟩, step267269⟩, True.intro⟩, step267270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267271 : Forces 13 101 13 [1,5,9,0,8,11,2,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267272 : Forces 13 101 13 [1,5,9,12,8,11,2,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step267273 : Forces 13 101 13 [1,5,9,0,8,11,2,12,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267274 : Forces 13 101 13 [1,5,9,0,8,11,2,0,10,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179415 : Forces 13 101 12 [1,5,9,0,8,11,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step267271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267273⟩, True.intro⟩, step267274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267275 : Forces 13 101 13 [1,5,9,0,8,0,2,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267276 : Forces 13 101 13 [1,5,9,12,8,0,2,11,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step267277 : Forces 13 101 13 [1,5,9,0,8,12,2,11,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step449376 : Forces 13 101 18 [1,5,9,0,8,0,2,11,10,12,4,3] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449377 : Forces 13 101 18 [1,5,9,17,8,0,2,11,10,12,4,3] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step449378 : Forces 13 101 18 [1,5,9,0,8,17,2,11,10,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step445059 : Forces 13 101 17 [1,5,9,0,8,0,2,11,10,12,4,3] [] Required := by
  refine splitGap ?_ step449376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449377⟩, True.intro⟩, step449378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433753 : Forces 13 101 16 [1,5,9,0,8,0,2,11,10,12,4,3] [] Required := by
  refine advance 9 11 ?_ step445059
  decide +kernel

theorem step407857 : Forces 13 101 15 [1,5,9,0,8,0,2,11,10,12,4,3] [] Required := by
  refine advance 0 3 ?_ step433753
  decide +kernel

theorem step356889 : Forces 13 101 14 [1,5,9,0,8,0,2,11,10,12,4,3] [] Required := by
  refine advance 1 3 ?_ step407857
  decide +kernel

theorem step267278 : Forces 13 101 13 [1,5,9,0,8,0,2,11,10,12,4,3] [] Required := by
  refine advance 6 8 ?_ step356889
  decide +kernel

theorem step179416 : Forces 13 101 12 [1,5,9,0,8,0,2,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step267275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267276⟩, True.intro⟩, step267277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179417 : Forces 13 101 12 [1,5,9,0,8,0,2,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111816 : Forces 13 101 11 [1,5,9,0,8,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step179413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179414⟩, True.intro⟩, step179415⟩, True.intro⟩, step179416⟩, True.intro⟩, step179417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111817 : Forces 13 101 11 [1,5,9,0,8,0,2,0,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step59416 : Forces 13 101 10 [1,5,9,0,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111813⟩, True.intro⟩, step111814⟩, True.intro⟩, step111815⟩, step111816⟩, step111817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111818 : Forces 13 101 11 [1,5,0,9,8,0,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111819 : Forces 13 101 11 [1,5,10,9,8,0,2,0,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step179418 : Forces 13 101 12 [1,5,0,9,8,10,2,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step179419 : Forces 13 101 12 [1,5,11,9,8,10,2,0,0,0,4,3] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step407858 : Forces 13 101 15 [1,5,0,9,8,10,2,11,0,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407859 : Forces 13 101 15 [1,5,14,9,8,10,2,11,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step407860 : Forces 13 101 15 [1,5,0,9,8,10,2,11,14,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step407861 : Forces 13 101 15 [1,5,0,9,8,10,2,11,0,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step356890 : Forces 13 101 14 [1,5,0,9,8,10,2,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step407858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407860⟩, step407861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267279 : Forces 13 101 13 [1,5,0,9,8,10,2,11,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step356890
  decide +kernel

theorem step179420 : Forces 13 101 12 [1,5,0,9,8,10,2,11,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267279
  decide +kernel

theorem step356891 : Forces 13 101 14 [1,5,0,9,8,10,2,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356892 : Forces 13 101 14 [1,5,13,9,8,10,2,0,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step407862 : Forces 13 101 15 [1,5,0,9,8,10,2,13,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407863 : Forces 13 101 15 [1,5,14,9,8,10,2,13,11,0,4,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step407864 : Forces 13 101 15 [1,5,0,9,8,10,2,13,11,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step356893 : Forces 13 101 14 [1,5,0,9,8,10,2,13,11,0,4,3] [] Required := by
  refine splitGap ?_ step407862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356894 : Forces 13 101 14 [1,5,0,9,8,10,2,0,11,13,4,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step267280 : Forces 13 101 13 [1,5,0,9,8,10,2,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step356891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356893⟩, True.intro⟩, step356894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179421 : Forces 13 101 12 [1,5,0,9,8,10,2,0,11,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267280
  decide +kernel

theorem step179422 : Forces 13 101 12 [1,5,0,9,8,10,2,0,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step111820 : Forces 13 101 11 [1,5,0,9,8,10,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step179418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179420⟩, step179421⟩, step179422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179423 : Forces 13 101 12 [1,5,0,9,8,0,2,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179424 : Forces 13 101 12 [1,5,11,9,8,0,2,10,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step407865 : Forces 13 101 15 [1,5,0,9,8,11,2,10,0,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407866 : Forces 13 101 15 [1,5,14,9,8,11,2,10,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step433754 : Forces 13 101 16 [1,5,0,9,8,11,2,10,14,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433755 : Forces 13 101 16 [1,5,15,9,8,11,2,10,14,0,4,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step433756 : Forces 13 101 16 [1,5,0,9,8,11,2,10,14,15,4,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step407867 : Forces 13 101 15 [1,5,0,9,8,11,2,10,14,0,4,3] [] Required := by
  refine splitGap ?_ step433754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407868 : Forces 13 101 15 [1,5,0,9,8,11,2,10,0,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step356895 : Forces 13 101 14 [1,5,0,9,8,11,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step407865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407867⟩, step407868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267281 : Forces 13 101 13 [1,5,0,9,8,11,2,10,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step356895
  decide +kernel

theorem step179425 : Forces 13 101 12 [1,5,0,9,8,11,2,10,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267281
  decide +kernel

theorem step356896 : Forces 13 101 14 [1,5,0,9,8,0,2,10,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step407869 : Forces 13 101 15 [1,5,13,9,8,0,2,10,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407870 : Forces 13 101 15 [1,5,13,9,8,14,2,10,11,0,4,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step407871 : Forces 13 101 15 [1,5,13,9,8,0,2,10,11,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step356897 : Forces 13 101 14 [1,5,13,9,8,0,2,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step407869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356898 : Forces 13 101 14 [1,5,0,9,8,13,2,10,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356899 : Forces 13 101 14 [1,5,0,9,8,0,2,10,11,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step267282 : Forces 13 101 13 [1,5,0,9,8,0,2,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step356896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356897⟩, True.intro⟩, True.intro⟩, step356898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179426 : Forces 13 101 12 [1,5,0,9,8,0,2,10,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267282
  decide +kernel

theorem step356900 : Forces 13 101 14 [1,5,0,9,8,0,2,10,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356901 : Forces 13 101 14 [1,5,13,9,8,0,2,10,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356902 : Forces 13 101 14 [1,5,0,9,8,13,2,10,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356903 : Forces 13 101 14 [1,5,0,9,8,0,2,10,13,11,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267283 : Forces 13 101 13 [1,5,0,9,8,0,2,10,0,11,4,3] [] Required := by
  refine splitGap ?_ step356900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356901⟩, True.intro⟩, True.intro⟩, step356902⟩, True.intro⟩, True.intro⟩, step356903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179427 : Forces 13 101 12 [1,5,0,9,8,0,2,10,0,11,4,3] [] Required := by
  refine advance 6 8 ?_ step267283
  decide +kernel

theorem step111821 : Forces 13 101 11 [1,5,0,9,8,0,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step179423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179424⟩, True.intro⟩, True.intro⟩, step179425⟩, True.intro⟩, True.intro⟩, step179426⟩, step179427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179428 : Forces 13 101 12 [1,5,0,9,8,0,2,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179429 : Forces 13 101 12 [1,5,11,9,8,0,2,0,10,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step267284 : Forces 13 101 13 [1,5,0,9,8,11,2,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267285 : Forces 13 101 13 [1,5,12,9,8,11,2,0,10,0,4,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step433757 : Forces 13 101 16 [1,5,0,9,8,11,2,12,10,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433758 : Forces 13 101 16 [1,5,15,9,8,11,2,12,10,0,4,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step433759 : Forces 13 101 16 [1,5,0,9,8,11,2,12,10,15,4,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step407872 : Forces 13 101 15 [1,5,0,9,8,11,2,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step433757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356904 : Forces 13 101 14 [1,5,0,9,8,11,2,12,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step407872
  decide +kernel

theorem step267286 : Forces 13 101 13 [1,5,0,9,8,11,2,12,10,0,4,3] [] Required := by
  refine advance 5 7 ?_ step356904
  decide +kernel

theorem step267287 : Forces 13 101 13 [1,5,0,9,8,11,2,0,10,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179430 : Forces 13 101 12 [1,5,0,9,8,11,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step267284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267286⟩, True.intro⟩, step267287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267288 : Forces 13 101 13 [1,5,0,9,8,0,2,11,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step267289 : Forces 13 101 13 [1,5,12,9,8,0,2,11,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step433760 : Forces 13 101 16 [1,5,0,9,8,12,2,11,10,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433761 : Forces 13 101 16 [1,5,15,9,8,12,2,11,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step433762 : Forces 13 101 16 [1,5,0,9,8,12,2,11,10,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407873 : Forces 13 101 15 [1,5,0,9,8,12,2,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step433760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356905 : Forces 13 101 14 [1,5,0,9,8,12,2,11,10,0,4,3] [] Required := by
  refine advance 5 7 ?_ step407873
  decide +kernel

theorem step267290 : Forces 13 101 13 [1,5,0,9,8,12,2,11,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step356905
  decide +kernel

theorem step267291 : Forces 13 101 13 [1,5,0,9,8,0,2,11,10,12,4,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step179431 : Forces 13 101 12 [1,5,0,9,8,0,2,11,10,0,4,3] [] Required := by
  refine splitGap ?_ step267288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267289⟩, True.intro⟩, True.intro⟩, step267290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267292 : Forces 13 101 13 [1,5,0,9,8,0,2,0,10,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267293 : Forces 13 101 13 [1,5,12,9,8,0,2,0,10,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step356906 : Forces 13 101 14 [1,5,0,9,8,12,2,0,10,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step356907 : Forces 13 101 14 [1,5,13,9,8,12,2,0,10,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356908 : Forces 13 101 14 [1,5,0,9,8,12,2,13,10,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step267294 : Forces 13 101 13 [1,5,0,9,8,12,2,0,10,11,4,3] [] Required := by
  refine splitGap ?_ step356906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267295 : Forces 13 101 13 [1,5,0,9,8,0,2,12,10,11,4,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step179432 : Forces 13 101 12 [1,5,0,9,8,0,2,0,10,11,4,3] [] Required := by
  refine splitGap ?_ step267292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267293⟩, True.intro⟩, True.intro⟩, step267294⟩, True.intro⟩, step267295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111822 : Forces 13 101 11 [1,5,0,9,8,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step179428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179429⟩, True.intro⟩, True.intro⟩, step179430⟩, True.intro⟩, step179431⟩, True.intro⟩, step179432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111823 : Forces 13 101 11 [1,5,0,9,8,0,2,0,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step59417 : Forces 13 101 10 [1,5,0,9,8,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111819⟩, True.intro⟩, True.intro⟩, step111820⟩, True.intro⟩, step111821⟩, step111822⟩, step111823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111824 : Forces 13 101 11 [1,5,0,0,8,9,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step111825 : Forces 13 101 11 [1,5,10,0,8,9,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(345,p 0x19653250712830841478e41852082902),(2069,p 0x65344841c2908),(1724,p 0x55344841c2108),(3793,p 0x4a52)] ?_
  decide +kernel

theorem step267296 : Forces 13 101 13 [1,5,0,10,8,9,2,0,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step267297 : Forces 13 101 13 [1,5,12,10,8,9,2,0,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step356909 : Forces 13 101 14 [1,5,0,10,8,9,2,12,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356910 : Forces 13 101 14 [1,5,13,10,8,9,2,12,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356911 : Forces 13 101 14 [1,5,0,10,8,9,2,12,13,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step356912 : Forces 13 101 14 [1,5,0,10,8,9,2,12,0,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step267298 : Forces 13 101 13 [1,5,0,10,8,9,2,12,0,0,4,3] [] Required := by
  refine splitGap ?_ step356909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356911⟩, step356912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356913 : Forces 13 101 14 [1,5,0,10,8,9,2,0,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356914 : Forces 13 101 14 [1,5,13,10,8,9,2,0,12,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step356915 : Forces 13 101 14 [1,5,0,10,8,9,2,13,12,0,4,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step356916 : Forces 13 101 14 [1,5,0,10,8,9,2,0,12,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step267299 : Forces 13 101 13 [1,5,0,10,8,9,2,0,12,0,4,3] [] Required := by
  refine splitGap ?_ step356913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356915⟩, True.intro⟩, step356916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267300 : Forces 13 101 13 [1,5,0,10,8,9,2,0,0,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step179433 : Forces 13 101 12 [1,5,0,10,8,9,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step267296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267298⟩, step267299⟩, step267300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111826 : Forces 13 101 11 [1,5,0,10,8,9,2,0,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179433
  decide +kernel

theorem step111827 : Forces 13 101 11 [1,5,0,0,8,9,2,10,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step267301 : Forces 13 101 13 [1,5,0,0,8,9,2,0,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step267302 : Forces 13 101 13 [1,5,12,0,8,9,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step356917 : Forces 13 101 14 [1,5,0,12,8,9,2,0,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356918 : Forces 13 101 14 [1,5,13,12,8,9,2,0,10,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step407874 : Forces 13 101 15 [1,5,0,12,8,9,2,13,10,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407875 : Forces 13 101 15 [1,5,14,12,8,9,2,13,10,0,4,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step407876 : Forces 13 101 15 [1,5,0,12,8,9,2,13,10,14,4,3] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step356919 : Forces 13 101 14 [1,5,0,12,8,9,2,13,10,0,4,3] [] Required := by
  refine splitGap ?_ step407874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356920 : Forces 13 101 14 [1,5,0,12,8,9,2,0,10,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267303 : Forces 13 101 13 [1,5,0,12,8,9,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step356917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356919⟩, True.intro⟩, step356920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356921 : Forces 13 101 14 [1,5,0,0,8,9,2,12,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step356922 : Forces 13 101 14 [1,5,13,0,8,9,2,12,10,0,4,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step433763 : Forces 13 101 16 [1,5,0,13,8,9,2,12,10,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433764 : Forces 13 101 16 [1,5,15,13,8,9,2,12,10,0,4,3] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step433765 : Forces 13 101 16 [1,5,0,13,8,9,2,12,10,15,4,3] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step407877 : Forces 13 101 15 [1,5,0,13,8,9,2,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step433763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356923 : Forces 13 101 14 [1,5,0,13,8,9,2,12,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step407877
  decide +kernel

theorem step356924 : Forces 13 101 14 [1,5,0,0,8,9,2,12,10,13,4,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step267304 : Forces 13 101 13 [1,5,0,0,8,9,2,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step356921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356922⟩, step356923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267305 : Forces 13 101 13 [1,5,0,0,8,9,2,0,10,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step179434 : Forces 13 101 12 [1,5,0,0,8,9,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step267301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267302⟩, step267303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267304⟩, True.intro⟩, step267305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111828 : Forces 13 101 11 [1,5,0,0,8,9,2,0,10,0,4,3] [] Required := by
  refine advance 5 7 ?_ step179434
  decide +kernel

theorem step111829 : Forces 13 101 11 [1,5,0,0,8,9,2,0,0,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step59418 : Forces 13 101 10 [1,5,0,0,8,9,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111825⟩, step111826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111827⟩, step111828⟩, step111829⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
