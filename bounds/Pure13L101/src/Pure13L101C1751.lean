import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44024 : Forces 13 101 9 [2,1,0,6,0,0,7,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44025 : Forces 13 101 9 [2,1,8,6,0,0,7,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44026 : Forces 13 101 9 [2,1,0,6,8,0,7,0,0,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x32cae4a0e44831439882c518828c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step154218 : Forces 13 101 11 [2,1,0,6,0,8,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154219 : Forces 13 101 11 [2,1,10,6,0,8,7,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step235504 : Forces 13 101 12 [2,1,0,6,10,8,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235505 : Forces 13 101 12 [2,1,11,6,10,8,7,0,0,0,4,5] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step235506 : Forces 13 101 12 [2,1,0,6,10,8,7,11,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331176 : Forces 13 101 13 [2,1,0,6,10,8,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331177 : Forces 13 101 13 [2,1,12,6,10,8,7,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step395414 : Forces 13 101 14 [2,1,0,6,10,8,7,12,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395415 : Forces 13 101 14 [2,1,13,6,10,8,7,12,11,0,4,5] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step395416 : Forces 13 101 14 [2,1,0,6,10,8,7,12,11,13,4,5] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step331178 : Forces 13 101 13 [2,1,0,6,10,8,7,12,11,0,4,5] [] Required := by
  refine splitGap ?_ step395414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331179 : Forces 13 101 13 [2,1,0,6,10,8,7,0,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235507 : Forces 13 101 12 [2,1,0,6,10,8,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331178⟩, True.intro⟩, step331179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235508 : Forces 13 101 12 [2,1,0,6,10,8,7,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154220 : Forces 13 101 11 [2,1,0,6,10,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235506⟩, step235507⟩, step235508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235509 : Forces 13 101 12 [2,1,0,6,0,8,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235510 : Forces 13 101 12 [2,1,11,6,0,8,7,10,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step235511 : Forces 13 101 12 [2,1,0,6,11,8,7,10,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step331180 : Forces 13 101 13 [2,1,0,6,0,8,7,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331181 : Forces 13 101 13 [2,1,12,6,0,8,7,10,11,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step395417 : Forces 13 101 14 [2,1,0,6,12,8,7,10,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395418 : Forces 13 101 14 [2,1,13,6,12,8,7,10,11,0,4,5] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step395419 : Forces 13 101 14 [2,1,0,6,12,8,7,10,11,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step331182 : Forces 13 101 13 [2,1,0,6,12,8,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step395417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331183 : Forces 13 101 13 [2,1,0,6,0,8,7,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235512 : Forces 13 101 12 [2,1,0,6,0,8,7,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step331180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331181⟩, True.intro⟩, step331182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235513 : Forces 13 101 12 [2,1,0,6,0,8,7,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154221 : Forces 13 101 11 [2,1,0,6,0,8,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step235509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235510⟩, True.intro⟩, step235511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235512⟩, step235513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235514 : Forces 13 101 12 [2,1,0,6,0,8,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235515 : Forces 13 101 12 [2,1,11,6,0,8,7,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step331184 : Forces 13 101 13 [2,1,0,6,11,8,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331185 : Forces 13 101 13 [2,1,12,6,11,8,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step331186 : Forces 13 101 13 [2,1,0,6,11,8,7,12,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step331187 : Forces 13 101 13 [2,1,0,6,11,8,7,0,10,12,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step235516 : Forces 13 101 12 [2,1,0,6,11,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331186⟩, True.intro⟩, step331187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331188 : Forces 13 101 13 [2,1,0,6,0,8,7,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331189 : Forces 13 101 13 [2,1,12,6,0,8,7,11,10,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step331190 : Forces 13 101 13 [2,1,0,6,12,8,7,11,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331191 : Forces 13 101 13 [2,1,0,6,0,8,7,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step235517 : Forces 13 101 12 [2,1,0,6,0,8,7,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step331188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331189⟩, True.intro⟩, step331190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235518 : Forces 13 101 12 [2,1,0,6,0,8,7,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154222 : Forces 13 101 11 [2,1,0,6,0,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235515⟩, True.intro⟩, step235516⟩, True.intro⟩, True.intro⟩, step235517⟩, True.intro⟩, step235518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235519 : Forces 13 101 12 [2,1,0,6,0,8,7,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step235520 : Forces 13 101 12 [2,1,11,6,0,8,7,0,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step235521 : Forces 13 101 12 [2,1,0,6,11,8,7,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step331192 : Forces 13 101 13 [2,1,0,6,0,8,7,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331193 : Forces 13 101 13 [2,1,12,6,0,8,7,11,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step331194 : Forces 13 101 13 [2,1,0,6,12,8,7,11,0,10,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331195 : Forces 13 101 13 [2,1,0,6,0,8,7,11,12,10,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step235522 : Forces 13 101 12 [2,1,0,6,0,8,7,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step331192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331193⟩, True.intro⟩, step331194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235523 : Forces 13 101 12 [2,1,0,6,0,8,7,0,11,10,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step154223 : Forces 13 101 11 [2,1,0,6,0,8,7,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step235519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235520⟩, True.intro⟩, step235521⟩, True.intro⟩, True.intro⟩, step235522⟩, step235523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91155 : Forces 13 101 10 [2,1,0,6,0,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154219⟩, True.intro⟩, step154220⟩, True.intro⟩, True.intro⟩, step154221⟩, step154222⟩, step154223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44027 : Forces 13 101 9 [2,1,0,6,0,8,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91155
  decide +kernel

theorem step154224 : Forces 13 101 11 [2,1,0,6,0,0,7,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154225 : Forces 13 101 11 [2,1,10,6,0,0,7,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step235524 : Forces 13 101 12 [2,1,0,6,10,0,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step235525 : Forces 13 101 12 [2,1,11,6,10,0,7,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step331196 : Forces 13 101 13 [2,1,0,6,10,11,7,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331197 : Forces 13 101 13 [2,1,12,6,10,11,7,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331198 : Forces 13 101 13 [2,1,0,6,10,11,7,8,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331199 : Forces 13 101 13 [2,1,0,6,10,11,7,8,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step235526 : Forces 13 101 12 [2,1,0,6,10,11,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step331196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331198⟩, step331199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235527 : Forces 13 101 12 [2,1,0,6,10,0,7,8,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step235528 : Forces 13 101 12 [2,1,0,6,10,0,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154226 : Forces 13 101 11 [2,1,0,6,10,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235525⟩, True.intro⟩, True.intro⟩, step235526⟩, True.intro⟩, True.intro⟩, step235527⟩, step235528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235529 : Forces 13 101 12 [2,1,0,6,0,10,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235530 : Forces 13 101 12 [2,1,11,6,0,10,7,8,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step235531 : Forces 13 101 12 [2,1,0,6,11,10,7,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331200 : Forces 13 101 13 [2,1,0,6,0,10,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331201 : Forces 13 101 13 [2,1,12,6,0,10,7,8,11,0,4,5] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step331202 : Forces 13 101 13 [2,1,0,6,12,10,7,8,11,0,4,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step331203 : Forces 13 101 13 [2,1,0,6,0,10,7,8,11,12,4,5] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step235532 : Forces 13 101 12 [2,1,0,6,0,10,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331201⟩, True.intro⟩, step331202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235533 : Forces 13 101 12 [2,1,0,6,0,10,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154227 : Forces 13 101 11 [2,1,0,6,0,10,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235530⟩, True.intro⟩, step235531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235532⟩, step235533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235534 : Forces 13 101 12 [2,1,0,6,0,0,7,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step235535 : Forces 13 101 12 [2,1,11,6,0,0,7,8,10,0,4,5] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step235536 : Forces 13 101 12 [2,1,0,6,11,0,7,8,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step235537 : Forces 13 101 12 [2,1,0,6,0,11,7,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235538 : Forces 13 101 12 [2,1,0,6,0,0,7,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154228 : Forces 13 101 11 [2,1,0,6,0,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step235534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235535⟩, True.intro⟩, step235536⟩, step235537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235539 : Forces 13 101 12 [2,1,0,6,0,0,7,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step235540 : Forces 13 101 12 [2,1,11,6,0,0,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331204 : Forces 13 101 13 [2,1,0,6,11,0,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331205 : Forces 13 101 13 [2,1,12,6,11,0,7,8,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step331206 : Forces 13 101 13 [2,1,0,6,11,12,7,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step331207 : Forces 13 101 13 [2,1,0,6,11,0,7,8,12,10,4,5] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step235541 : Forces 13 101 12 [2,1,0,6,11,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331205⟩, True.intro⟩, True.intro⟩, step331206⟩, True.intro⟩, True.intro⟩, step331207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331208 : Forces 13 101 13 [2,1,0,6,0,11,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331209 : Forces 13 101 13 [2,1,12,6,0,11,7,8,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step331210 : Forces 13 101 13 [2,1,0,6,12,11,7,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step331211 : Forces 13 101 13 [2,1,0,6,0,11,7,8,12,10,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step235542 : Forces 13 101 12 [2,1,0,6,0,11,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331209⟩, True.intro⟩, step331210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235543 : Forces 13 101 12 [2,1,0,6,0,0,7,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154229 : Forces 13 101 11 [2,1,0,6,0,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step235539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235540⟩, True.intro⟩, step235541⟩, step235542⟩, True.intro⟩, True.intro⟩, step235543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91156 : Forces 13 101 10 [2,1,0,6,0,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154225⟩, True.intro⟩, step154226⟩, step154227⟩, True.intro⟩, True.intro⟩, step154228⟩, step154229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44028 : Forces 13 101 9 [2,1,0,6,0,0,7,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91156
  decide +kernel

theorem step154230 : Forces 13 101 11 [2,1,0,6,0,0,7,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154231 : Forces 13 101 11 [2,1,10,6,0,0,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step235544 : Forces 13 101 12 [2,1,0,6,10,0,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step235545 : Forces 13 101 12 [2,1,11,6,10,0,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step331212 : Forces 13 101 13 [2,1,0,6,10,11,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331213 : Forces 13 101 13 [2,1,12,6,10,11,7,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step331214 : Forces 13 101 13 [2,1,0,6,10,11,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331215 : Forces 13 101 13 [2,1,0,6,10,11,7,0,8,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step235546 : Forces 13 101 12 [2,1,0,6,10,11,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331214⟩, True.intro⟩, step331215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235547 : Forces 13 101 12 [2,1,0,6,10,0,7,11,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step235548 : Forces 13 101 12 [2,1,0,6,10,0,7,0,8,11,4,5] [] Required := by
  refine priced 33 [(1,p 0x325a0e4c831439882c518828c2),(3,p 0x2e4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step154232 : Forces 13 101 11 [2,1,0,6,10,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235545⟩, True.intro⟩, True.intro⟩, step235546⟩, True.intro⟩, step235547⟩, True.intro⟩, step235548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235549 : Forces 13 101 12 [2,1,0,6,0,10,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step235550 : Forces 13 101 12 [2,1,11,6,0,10,7,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step235551 : Forces 13 101 12 [2,1,0,6,11,10,7,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331216 : Forces 13 101 13 [2,1,0,6,0,10,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331217 : Forces 13 101 13 [2,1,12,6,0,10,7,11,8,0,4,5] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step331218 : Forces 13 101 13 [2,1,0,6,12,10,7,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331219 : Forces 13 101 13 [2,1,0,6,0,10,7,11,8,12,4,5] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step235552 : Forces 13 101 12 [2,1,0,6,0,10,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331217⟩, True.intro⟩, step331218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235553 : Forces 13 101 12 [2,1,0,6,0,10,7,0,8,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154233 : Forces 13 101 11 [2,1,0,6,0,10,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235550⟩, True.intro⟩, step235551⟩, True.intro⟩, True.intro⟩, step235552⟩, True.intro⟩, step235553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235554 : Forces 13 101 12 [2,1,0,6,0,0,7,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step235555 : Forces 13 101 12 [2,1,11,6,0,0,7,10,8,0,4,5] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step235556 : Forces 13 101 12 [2,1,0,6,11,0,7,10,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step235557 : Forces 13 101 12 [2,1,0,6,0,11,7,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235558 : Forces 13 101 12 [2,1,0,6,0,0,7,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154234 : Forces 13 101 11 [2,1,0,6,0,0,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step235554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235555⟩, True.intro⟩, step235556⟩, step235557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154235 : Forces 13 101 11 [2,1,0,6,0,0,7,0,8,10,4,5] [] Required := by
  refine priced 9996 [(370,p 0x64b41c9a239482c518828c2),(1111,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91157 : Forces 13 101 10 [2,1,0,6,0,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154231⟩, True.intro⟩, step154232⟩, step154233⟩, True.intro⟩, step154234⟩, True.intro⟩, step154235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44029 : Forces 13 101 9 [2,1,0,6,0,0,7,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91157
  decide +kernel

theorem step154236 : Forces 13 101 11 [2,1,0,6,0,0,7,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154237 : Forces 13 101 11 [2,1,10,6,0,0,7,0,0,8,4,5] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step235559 : Forces 13 101 12 [2,1,0,6,10,0,7,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step235560 : Forces 13 101 12 [2,1,11,6,10,0,7,0,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step395420 : Forces 13 101 14 [2,1,0,6,10,11,7,0,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step395421 : Forces 13 101 14 [2,1,13,6,10,11,7,0,0,8,4,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step428831 : Forces 13 101 15 [2,1,0,6,10,11,7,13,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428832 : Forces 13 101 15 [2,1,14,6,10,11,7,13,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428833 : Forces 13 101 15 [2,1,0,6,10,11,7,13,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step395422 : Forces 13 101 14 [2,1,0,6,10,11,7,13,0,8,4,5] [] Required := by
  refine splitGap ?_ step428831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395423 : Forces 13 101 14 [2,1,0,6,10,11,7,0,13,8,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step331220 : Forces 13 101 13 [2,1,0,6,10,11,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step395420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395422⟩, step395423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235561 : Forces 13 101 12 [2,1,0,6,10,11,7,0,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331220
  decide +kernel

theorem step395424 : Forces 13 101 14 [2,1,0,6,10,0,7,11,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395425 : Forces 13 101 14 [2,1,13,6,10,0,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step428834 : Forces 13 101 15 [2,1,0,6,10,13,7,11,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428835 : Forces 13 101 15 [2,1,14,6,10,13,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428836 : Forces 13 101 15 [2,1,0,6,10,13,7,11,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step395426 : Forces 13 101 14 [2,1,0,6,10,13,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step428834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395427 : Forces 13 101 14 [2,1,0,6,10,0,7,11,13,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step331221 : Forces 13 101 13 [2,1,0,6,10,0,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step395424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395425⟩, True.intro⟩, True.intro⟩, step395426⟩, True.intro⟩, True.intro⟩, step395427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235562 : Forces 13 101 12 [2,1,0,6,10,0,7,11,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331221
  decide +kernel

theorem step235563 : Forces 13 101 12 [2,1,0,6,10,0,7,0,11,8,4,5] [] Required := by
  refine priced 33 [(1,p 0x325a0e4c831439882c518828c2),(3,p 0x2e4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step154238 : Forces 13 101 11 [2,1,0,6,10,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step235559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235560⟩, True.intro⟩, True.intro⟩, step235561⟩, True.intro⟩, step235562⟩, step235563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154239 : Forces 13 101 11 [2,1,0,6,0,10,7,0,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step154240 : Forces 13 101 11 [2,1,0,6,0,0,7,10,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step154241 : Forces 13 101 11 [2,1,0,6,0,0,7,0,10,8,4,5] [] Required := by
  refine priced 9998 [(769,p 0x5c941c89e31482c418820c2),(769,p 0x4c841c79a314824418820c2),(2308,p 0x21081a294a)] ?_
  decide +kernel

theorem step91158 : Forces 13 101 10 [2,1,0,6,0,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step154236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154237⟩, True.intro⟩, step154238⟩, step154239⟩, True.intro⟩, step154240⟩, step154241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44030 : Forces 13 101 9 [2,1,0,6,0,0,7,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91158
  decide +kernel

theorem step19652 : Forces 13 101 8 [2,1,0,6,0,0,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44025⟩, True.intro⟩, step44026⟩, step44027⟩, True.intro⟩, step44028⟩, step44029⟩, step44030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44031 : Forces 13 101 9 [2,1,0,6,0,0,0,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44032 : Forces 13 101 9 [2,1,8,6,0,0,0,7,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44033 : Forces 13 101 9 [2,1,0,6,8,0,0,7,0,0,4,5] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154242 : Forces 13 101 11 [2,1,0,6,0,8,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154243 : Forces 13 101 11 [2,1,10,6,0,8,0,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step154244 : Forces 13 101 11 [2,1,0,6,10,8,0,7,0,0,4,5] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step235564 : Forces 13 101 12 [2,1,0,6,0,8,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235565 : Forces 13 101 12 [2,1,11,6,0,8,10,7,0,0,4,5] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step235566 : Forces 13 101 12 [2,1,0,6,11,8,10,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step235567 : Forces 13 101 12 [2,1,0,6,0,8,10,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step331222 : Forces 13 101 13 [2,1,0,6,0,8,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331223 : Forces 13 101 13 [2,1,12,6,0,8,10,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331224 : Forces 13 101 13 [2,1,0,6,12,8,10,7,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step331225 : Forces 13 101 13 [2,1,0,6,0,8,10,7,12,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x2239482c518828c2),(666,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step235568 : Forces 13 101 12 [2,1,0,6,0,8,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step331222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331223⟩, True.intro⟩, step331224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154245 : Forces 13 101 11 [2,1,0,6,0,8,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235565⟩, True.intro⟩, step235566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235567⟩, step235568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235569 : Forces 13 101 12 [2,1,0,6,0,8,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235570 : Forces 13 101 12 [2,1,11,6,0,8,0,7,10,0,4,5] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step235571 : Forces 13 101 12 [2,1,0,6,11,8,0,7,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step331226 : Forces 13 101 13 [2,1,0,6,0,8,11,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331227 : Forces 13 101 13 [2,1,12,6,0,8,11,7,10,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step331228 : Forces 13 101 13 [2,1,0,6,12,8,11,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331229 : Forces 13 101 13 [2,1,0,6,0,8,11,7,10,12,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step235572 : Forces 13 101 12 [2,1,0,6,0,8,11,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step331226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331227⟩, True.intro⟩, step331228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235573 : Forces 13 101 12 [2,1,0,6,0,8,0,7,10,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154246 : Forces 13 101 11 [2,1,0,6,0,8,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step235569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235570⟩, True.intro⟩, step235571⟩, True.intro⟩, step235572⟩, True.intro⟩, True.intro⟩, step235573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235574 : Forces 13 101 12 [2,1,0,6,0,8,0,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235575 : Forces 13 101 12 [2,1,11,6,0,8,0,7,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step235576 : Forces 13 101 12 [2,1,0,6,11,8,0,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step235577 : Forces 13 101 12 [2,1,0,6,0,8,11,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step235578 : Forces 13 101 12 [2,1,0,6,0,8,0,7,11,10,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154247 : Forces 13 101 11 [2,1,0,6,0,8,0,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step235574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235575⟩, True.intro⟩, step235576⟩, True.intro⟩, step235577⟩, True.intro⟩, step235578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91159 : Forces 13 101 10 [2,1,0,6,0,8,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154243⟩, True.intro⟩, step154244⟩, True.intro⟩, step154245⟩, True.intro⟩, step154246⟩, step154247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44034 : Forces 13 101 9 [2,1,0,6,0,8,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91159
  decide +kernel

theorem step154248 : Forces 13 101 11 [2,1,0,6,0,0,8,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154249 : Forces 13 101 11 [2,1,10,6,0,0,8,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step235579 : Forces 13 101 12 [2,1,0,6,10,0,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step235580 : Forces 13 101 12 [2,1,11,6,10,0,8,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step331230 : Forces 13 101 13 [2,1,0,6,10,11,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331231 : Forces 13 101 13 [2,1,12,6,10,11,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331232 : Forces 13 101 13 [2,1,0,6,10,11,8,7,12,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step331233 : Forces 13 101 13 [2,1,0,6,10,11,8,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step235581 : Forces 13 101 12 [2,1,0,6,10,11,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331232⟩, step331233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235582 : Forces 13 101 12 [2,1,0,6,10,0,8,7,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step235583 : Forces 13 101 12 [2,1,0,6,10,0,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154250 : Forces 13 101 11 [2,1,0,6,10,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235580⟩, True.intro⟩, True.intro⟩, step235581⟩, True.intro⟩, True.intro⟩, step235582⟩, step235583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235584 : Forces 13 101 12 [2,1,0,6,0,10,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step235585 : Forces 13 101 12 [2,1,11,6,0,10,8,7,0,0,4,5] [] Required := by
  refine collision 1 4 5 7 18 ?_
  decide +kernel

theorem step331234 : Forces 13 101 13 [2,1,0,6,11,10,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331235 : Forces 13 101 13 [2,1,12,6,11,10,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331236 : Forces 13 101 13 [2,1,0,6,11,10,8,7,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331237 : Forces 13 101 13 [2,1,0,6,11,10,8,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step235586 : Forces 13 101 12 [2,1,0,6,11,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step331234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331236⟩, step331237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235587 : Forces 13 101 12 [2,1,0,6,0,10,8,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235588 : Forces 13 101 12 [2,1,0,6,0,10,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154251 : Forces 13 101 11 [2,1,0,6,0,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step235584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235585⟩, True.intro⟩, step235586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235587⟩, step235588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154252 : Forces 13 101 11 [2,1,0,6,0,0,8,7,10,0,4,5] [] Required := by
  refine priced 10000 [(758,p 0x19314918a40a51c9a239482c518828c2),(151,p 0xc98a48b5209a239482c518828c2),(303,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step235589 : Forces 13 101 12 [2,1,0,6,0,0,8,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step235590 : Forces 13 101 12 [2,1,11,6,0,0,8,7,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331238 : Forces 13 101 13 [2,1,0,6,11,0,8,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331239 : Forces 13 101 13 [2,1,12,6,11,0,8,7,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step395428 : Forces 13 101 14 [2,1,0,6,11,12,8,7,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395429 : Forces 13 101 14 [2,1,13,6,11,12,8,7,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395430 : Forces 13 101 14 [2,1,0,6,11,12,8,7,13,10,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step331240 : Forces 13 101 13 [2,1,0,6,11,12,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step395428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331241 : Forces 13 101 13 [2,1,0,6,11,0,8,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step235591 : Forces 13 101 12 [2,1,0,6,11,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step331238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331239⟩, True.intro⟩, True.intro⟩, step331240⟩, True.intro⟩, True.intro⟩, step331241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235592 : Forces 13 101 12 [2,1,0,6,0,11,8,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step235593 : Forces 13 101 12 [2,1,0,6,0,0,8,7,11,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154253 : Forces 13 101 11 [2,1,0,6,0,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step235589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235590⟩, True.intro⟩, step235591⟩, step235592⟩, True.intro⟩, True.intro⟩, step235593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91160 : Forces 13 101 10 [2,1,0,6,0,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step154248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154249⟩, True.intro⟩, step154250⟩, step154251⟩, True.intro⟩, True.intro⟩, step154252⟩, step154253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44035 : Forces 13 101 9 [2,1,0,6,0,0,8,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91160
  decide +kernel

theorem step44036 : Forces 13 101 9 [2,1,0,6,0,0,0,7,8,0,4,5] [] Required := by
  refine priced 10002 [(641,p 0x3262923148269a239482c518828c2),(128,p 0x32629231482699e31482c518828c2),(257,p 0x3262922d482699e31482c518828c2),(128,p 0x3262922d482699a314824418820c2),(769,p 0x1e318c)] ?_
  decide +kernel

theorem step154254 : Forces 13 101 11 [2,1,0,6,0,0,0,7,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step154255 : Forces 13 101 11 [2,1,10,6,0,0,0,7,0,8,4,5] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step154256 : Forces 13 101 11 [2,1,0,6,10,0,0,7,0,8,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step235594 : Forces 13 101 12 [2,1,0,6,0,10,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step235595 : Forces 13 101 12 [2,1,11,6,0,10,0,7,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step235596 : Forces 13 101 12 [2,1,0,6,11,10,0,7,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step395431 : Forces 13 101 14 [2,1,0,6,0,10,11,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395432 : Forces 13 101 14 [2,1,13,6,0,10,11,7,0,8,4,5] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step428837 : Forces 13 101 15 [2,1,0,6,13,10,11,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428838 : Forces 13 101 15 [2,1,14,6,13,10,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428839 : Forces 13 101 15 [2,1,0,6,13,10,11,7,14,8,4,5] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step395433 : Forces 13 101 14 [2,1,0,6,13,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step428837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395434 : Forces 13 101 14 [2,1,0,6,0,10,11,7,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step331242 : Forces 13 101 13 [2,1,0,6,0,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step395431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395432⟩, True.intro⟩, step395433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235597 : Forces 13 101 12 [2,1,0,6,0,10,11,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331242
  decide +kernel

theorem step235598 : Forces 13 101 12 [2,1,0,6,0,10,0,7,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154257 : Forces 13 101 11 [2,1,0,6,0,10,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step235594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235595⟩, True.intro⟩, step235596⟩, True.intro⟩, step235597⟩, True.intro⟩, step235598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154258 : Forces 13 101 11 [2,1,0,6,0,0,10,7,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step154259 : Forces 13 101 11 [2,1,0,6,0,0,0,7,10,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step91161 : Forces 13 101 10 [2,1,0,6,0,0,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step154254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154255⟩, True.intro⟩, step154256⟩, step154257⟩, step154258⟩, True.intro⟩, step154259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44037 : Forces 13 101 9 [2,1,0,6,0,0,0,7,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91161
  decide +kernel

theorem step19653 : Forces 13 101 8 [2,1,0,6,0,0,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step44031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44032⟩, True.intro⟩, step44033⟩, step44034⟩, step44035⟩, True.intro⟩, step44036⟩, step44037⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
