import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42188 : Forces 13 101 9 [1,0,0,4,0,0,6,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step149042 : Forces 13 101 11 [1,8,0,4,0,0,6,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227221 : Forces 13 101 12 [1,8,10,4,0,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step227222 : Forces 13 101 12 [1,8,10,4,11,0,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step320442 : Forces 13 101 13 [1,8,10,4,0,11,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320443 : Forces 13 101 13 [1,8,10,4,12,11,6,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step320444 : Forces 13 101 13 [1,8,10,4,0,11,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step320445 : Forces 13 101 13 [1,8,10,4,0,11,6,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227223 : Forces 13 101 12 [1,8,10,4,0,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320443⟩, True.intro⟩, True.intro⟩, step320444⟩, True.intro⟩, step320445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227224 : Forces 13 101 12 [1,8,10,4,0,0,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step227225 : Forces 13 101 12 [1,8,10,4,0,0,6,0,7,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149043 : Forces 13 101 11 [1,8,10,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227222⟩, step227223⟩, True.intro⟩, step227224⟩, True.intro⟩, step227225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227226 : Forces 13 101 12 [1,8,0,4,10,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227227 : Forces 13 101 12 [1,8,11,4,10,0,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step320446 : Forces 13 101 13 [1,8,0,4,10,11,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320447 : Forces 13 101 13 [1,8,12,4,10,11,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step320448 : Forces 13 101 13 [1,8,0,4,10,11,6,12,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step320449 : Forces 13 101 13 [1,8,0,4,10,11,6,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227228 : Forces 13 101 12 [1,8,0,4,10,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320448⟩, True.intro⟩, step320449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320450 : Forces 13 101 13 [1,8,0,4,10,0,6,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320451 : Forces 13 101 13 [1,8,12,4,10,0,6,11,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step320452 : Forces 13 101 13 [1,8,0,4,10,12,6,11,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step320453 : Forces 13 101 13 [1,8,0,4,10,0,6,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227229 : Forces 13 101 12 [1,8,0,4,10,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step320450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320451⟩, True.intro⟩, True.intro⟩, step320452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227230 : Forces 13 101 12 [1,8,0,4,10,0,6,0,7,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149044 : Forces 13 101 11 [1,8,0,4,10,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227227⟩, True.intro⟩, True.intro⟩, step227228⟩, True.intro⟩, step227229⟩, True.intro⟩, step227230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227231 : Forces 13 101 12 [1,8,0,4,0,10,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320454 : Forces 13 101 13 [1,8,11,4,0,10,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320455 : Forces 13 101 13 [1,8,11,4,12,10,6,0,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step320456 : Forces 13 101 13 [1,8,11,4,0,10,6,12,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step320457 : Forces 13 101 13 [1,8,11,4,0,10,6,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227232 : Forces 13 101 12 [1,8,11,4,0,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320455⟩, True.intro⟩, True.intro⟩, step320456⟩, True.intro⟩, step320457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320458 : Forces 13 101 13 [1,8,0,4,11,10,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320459 : Forces 13 101 13 [1,8,12,4,11,10,6,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step320460 : Forces 13 101 13 [1,8,0,4,11,10,6,12,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step320461 : Forces 13 101 13 [1,8,0,4,11,10,6,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227233 : Forces 13 101 12 [1,8,0,4,11,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320460⟩, True.intro⟩, step320461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320462 : Forces 13 101 13 [1,8,0,4,0,10,6,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320463 : Forces 13 101 13 [1,8,12,4,0,10,6,11,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step320464 : Forces 13 101 13 [1,8,0,4,12,10,6,11,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step320465 : Forces 13 101 13 [1,8,0,4,0,10,6,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227234 : Forces 13 101 12 [1,8,0,4,0,10,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step320462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320463⟩, True.intro⟩, step320464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227235 : Forces 13 101 12 [1,8,0,4,0,10,6,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149045 : Forces 13 101 11 [1,8,0,4,0,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227232⟩, True.intro⟩, step227233⟩, True.intro⟩, True.intro⟩, step227234⟩, True.intro⟩, step227235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227236 : Forces 13 101 12 [1,8,0,4,0,0,6,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227237 : Forces 13 101 12 [1,8,11,4,0,0,6,10,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step320466 : Forces 13 101 13 [1,8,0,4,11,0,6,10,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step320467 : Forces 13 101 13 [1,8,12,4,11,0,6,10,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320468 : Forces 13 101 13 [1,8,0,4,11,12,6,10,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step320469 : Forces 13 101 13 [1,8,0,4,11,0,6,10,7,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227238 : Forces 13 101 12 [1,8,0,4,11,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step320466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320467⟩, True.intro⟩, True.intro⟩, step320468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227239 : Forces 13 101 12 [1,8,0,4,0,11,6,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step227240 : Forces 13 101 12 [1,8,0,4,0,0,6,10,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149046 : Forces 13 101 11 [1,8,0,4,0,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step227236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227237⟩, True.intro⟩, step227238⟩, step227239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227241 : Forces 13 101 12 [1,8,0,4,0,0,6,0,7,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227242 : Forces 13 101 12 [1,8,11,4,0,0,6,0,7,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step227243 : Forces 13 101 12 [1,8,0,4,11,0,6,0,7,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step227244 : Forces 13 101 12 [1,8,0,4,0,11,6,0,7,10,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step227245 : Forces 13 101 12 [1,8,0,4,0,0,6,11,7,10,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step149047 : Forces 13 101 11 [1,8,0,4,0,0,6,0,7,10,3,2] [] Required := by
  refine splitGap ?_ step227241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227242⟩, True.intro⟩, step227243⟩, step227244⟩, True.intro⟩, step227245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87254 : Forces 13 101 10 [1,8,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step149042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149043⟩, True.intro⟩, step149044⟩, step149045⟩, True.intro⟩, step149046⟩, True.intro⟩, step149047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42189 : Forces 13 101 9 [1,8,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87254
  decide +kernel

theorem step87255 : Forces 13 101 10 [1,0,8,4,0,0,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step227246 : Forces 13 101 12 [1,9,8,4,0,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step227247 : Forces 13 101 12 [1,9,8,4,11,0,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step227248 : Forces 13 101 12 [1,9,8,4,0,11,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step227249 : Forces 13 101 12 [1,9,8,4,0,0,6,11,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step227250 : Forces 13 101 12 [1,9,8,4,0,0,6,0,7,11,3,2] [] Required := by
  refine collision 1 4 8 11 21 ?_
  decide +kernel

theorem step149048 : Forces 13 101 11 [1,9,8,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227247⟩, step227248⟩, True.intro⟩, step227249⟩, True.intro⟩, step227250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87256 : Forces 13 101 10 [1,9,8,4,0,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149048
  decide +kernel

theorem step87257 : Forces 13 101 10 [1,0,8,4,9,0,6,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87258 : Forces 13 101 10 [1,0,8,4,0,9,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step149049 : Forces 13 101 11 [1,0,8,4,0,0,6,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step149050 : Forces 13 101 11 [1,10,8,4,0,0,6,9,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step149051 : Forces 13 101 11 [1,0,8,4,10,0,6,9,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step149052 : Forces 13 101 11 [1,0,8,4,0,10,6,9,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step149053 : Forces 13 101 11 [1,0,8,4,0,0,6,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87259 : Forces 13 101 10 [1,0,8,4,0,0,6,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step149049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149050⟩, True.intro⟩, True.intro⟩, step149051⟩, step149052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87260 : Forces 13 101 10 [1,0,8,4,0,0,6,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42190 : Forces 13 101 9 [1,0,8,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87256⟩, True.intro⟩, True.intro⟩, step87257⟩, step87258⟩, True.intro⟩, step87259⟩, True.intro⟩, step87260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87261 : Forces 13 101 10 [1,0,0,4,8,0,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step227251 : Forces 13 101 12 [1,9,0,4,8,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step227252 : Forces 13 101 12 [1,9,11,4,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step388682 : Forces 13 101 14 [1,9,0,4,8,11,6,0,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step388683 : Forces 13 101 14 [1,9,13,4,8,11,6,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step388684 : Forces 13 101 14 [1,9,0,4,8,11,6,13,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step388685 : Forces 13 101 14 [1,9,0,4,8,11,6,0,7,13,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step320470 : Forces 13 101 13 [1,9,0,4,8,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step388682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388684⟩, True.intro⟩, step388685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227253 : Forces 13 101 12 [1,9,0,4,8,11,6,0,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step320470
  decide +kernel

theorem step388686 : Forces 13 101 14 [1,9,0,4,8,0,6,11,7,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step388687 : Forces 13 101 14 [1,9,13,4,8,0,6,11,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step388688 : Forces 13 101 14 [1,9,0,4,8,13,6,11,7,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step388689 : Forces 13 101 14 [1,9,0,4,8,0,6,11,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step320471 : Forces 13 101 13 [1,9,0,4,8,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step388686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388687⟩, True.intro⟩, True.intro⟩, step388688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227254 : Forces 13 101 12 [1,9,0,4,8,0,6,11,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step320471
  decide +kernel

theorem step388690 : Forces 13 101 14 [1,9,0,4,8,0,6,0,7,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step388691 : Forces 13 101 14 [1,9,13,4,8,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step388692 : Forces 13 101 14 [1,9,0,4,8,13,6,0,7,11,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step388693 : Forces 13 101 14 [1,9,0,4,8,0,6,13,7,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step320472 : Forces 13 101 13 [1,9,0,4,8,0,6,0,7,11,3,2] [] Required := by
  refine splitGap ?_ step388690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388691⟩, True.intro⟩, True.intro⟩, step388692⟩, True.intro⟩, step388693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227255 : Forces 13 101 12 [1,9,0,4,8,0,6,0,7,11,3,2] [] Required := by
  refine advance 3 5 ?_ step320472
  decide +kernel

theorem step149054 : Forces 13 101 11 [1,9,0,4,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227252⟩, True.intro⟩, True.intro⟩, step227253⟩, True.intro⟩, step227254⟩, True.intro⟩, step227255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87262 : Forces 13 101 10 [1,9,0,4,8,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149054
  decide +kernel

theorem step87263 : Forces 13 101 10 [1,0,9,4,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87264 : Forces 13 101 10 [1,0,0,4,8,9,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082)] ?_
  decide +kernel

theorem step87265 : Forces 13 101 10 [1,0,0,4,8,0,6,9,7,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87266 : Forces 13 101 10 [1,0,0,4,8,0,6,0,7,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42191 : Forces 13 101 9 [1,0,0,4,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87262⟩, step87263⟩, True.intro⟩, True.intro⟩, step87264⟩, True.intro⟩, step87265⟩, True.intro⟩, step87266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87267 : Forces 13 101 10 [1,0,0,4,0,8,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step227256 : Forces 13 101 12 [1,9,0,4,0,8,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step320473 : Forces 13 101 13 [1,9,11,4,0,8,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step320474 : Forces 13 101 13 [1,9,11,4,12,8,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step320475 : Forces 13 101 13 [1,9,11,4,0,8,6,12,7,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step320476 : Forces 13 101 13 [1,9,11,4,0,8,6,0,7,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227257 : Forces 13 101 12 [1,9,11,4,0,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320474⟩, True.intro⟩, True.intro⟩, step320475⟩, True.intro⟩, step320476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320477 : Forces 13 101 13 [1,9,0,4,11,8,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step320478 : Forces 13 101 13 [1,9,12,4,11,8,6,0,7,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step320479 : Forces 13 101 13 [1,9,0,4,11,8,6,12,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step320480 : Forces 13 101 13 [1,9,0,4,11,8,6,0,7,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227258 : Forces 13 101 12 [1,9,0,4,11,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step320477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320479⟩, True.intro⟩, step320480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320481 : Forces 13 101 13 [1,9,0,4,0,8,6,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320482 : Forces 13 101 13 [1,9,12,4,0,8,6,11,7,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step320483 : Forces 13 101 13 [1,9,0,4,12,8,6,11,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step320484 : Forces 13 101 13 [1,9,0,4,0,8,6,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227259 : Forces 13 101 12 [1,9,0,4,0,8,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step320481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320482⟩, True.intro⟩, step320483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227260 : Forces 13 101 12 [1,9,0,4,0,8,6,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step149055 : Forces 13 101 11 [1,9,0,4,0,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step227256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227257⟩, True.intro⟩, step227258⟩, True.intro⟩, True.intro⟩, step227259⟩, True.intro⟩, step227260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87268 : Forces 13 101 10 [1,9,0,4,0,8,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149055
  decide +kernel

theorem step87269 : Forces 13 101 10 [1,0,9,4,0,8,6,0,7,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step87270 : Forces 13 101 10 [1,0,0,4,9,8,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082)] ?_
  decide +kernel

theorem step149056 : Forces 13 101 11 [1,0,0,4,0,8,6,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320485 : Forces 13 101 13 [1,10,0,4,0,8,6,9,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320486 : Forces 13 101 13 [1,10,12,4,0,8,6,9,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320487 : Forces 13 101 13 [1,10,0,4,12,8,6,9,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320488 : Forces 13 101 13 [1,10,0,4,0,8,6,9,7,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227261 : Forces 13 101 12 [1,10,0,4,0,8,6,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step320485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320486⟩, True.intro⟩, step320487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149057 : Forces 13 101 11 [1,10,0,4,0,8,6,9,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227261
  decide +kernel

theorem step149058 : Forces 13 101 11 [1,0,10,4,0,8,6,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step149059 : Forces 13 101 11 [1,0,0,4,10,8,6,9,7,0,3,2] [] Required := by
  refine collision 3 6 6 9 22 ?_
  decide +kernel

theorem step149060 : Forces 13 101 11 [1,0,0,4,0,8,6,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87271 : Forces 13 101 10 [1,0,0,4,0,8,6,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step149056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149057⟩, step149058⟩, True.intro⟩, step149059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87272 : Forces 13 101 10 [1,0,0,4,0,8,6,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step42192 : Forces 13 101 9 [1,0,0,4,0,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step87267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87268⟩, step87269⟩, True.intro⟩, step87270⟩, True.intro⟩, True.intro⟩, step87271⟩, True.intro⟩, step87272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87273 : Forces 13 101 10 [1,0,0,4,0,0,6,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step227262 : Forces 13 101 12 [1,9,0,4,0,0,6,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step227263 : Forces 13 101 12 [1,9,11,4,0,0,6,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step227264 : Forces 13 101 12 [1,9,0,4,11,0,6,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step320489 : Forces 13 101 13 [1,9,0,4,0,11,6,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320490 : Forces 13 101 13 [1,9,12,4,0,11,6,8,7,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step320491 : Forces 13 101 13 [1,9,0,4,12,11,6,8,7,0,3,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step320492 : Forces 13 101 13 [1,9,0,4,0,11,6,8,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227265 : Forces 13 101 12 [1,9,0,4,0,11,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step320489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320490⟩, True.intro⟩, step320491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227266 : Forces 13 101 12 [1,9,0,4,0,0,6,8,7,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step149061 : Forces 13 101 11 [1,9,0,4,0,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step227262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227263⟩, True.intro⟩, step227264⟩, step227265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87274 : Forces 13 101 10 [1,9,0,4,0,0,6,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149061
  decide +kernel

theorem step149062 : Forces 13 101 11 [1,0,9,4,0,0,6,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step320493 : Forces 13 101 13 [1,10,9,4,0,0,6,8,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step450340 : Forces 13 101 18 [1,10,9,4,12,0,6,8,7,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step450341 : Forces 13 101 18 [1,10,9,4,12,17,6,8,7,0,3,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step450342 : Forces 13 101 18 [1,10,9,4,12,0,6,8,7,17,3,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step448474 : Forces 13 101 17 [1,10,9,4,12,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step450340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441813 : Forces 13 101 16 [1,10,9,4,12,0,6,8,7,0,3,2] [] Required := by
  refine advance 3 5 ?_ step448474
  decide +kernel

theorem step425170 : Forces 13 101 15 [1,10,9,4,12,0,6,8,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441813
  decide +kernel

theorem step388694 : Forces 13 101 14 [1,10,9,4,12,0,6,8,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step425170
  decide +kernel

theorem step320494 : Forces 13 101 13 [1,10,9,4,12,0,6,8,7,0,3,2] [] Required := by
  refine advance 2 4 ?_ step388694
  decide +kernel

theorem step448475 : Forces 13 101 17 [1,10,9,4,0,12,6,8,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448476 : Forces 13 101 17 [1,10,9,4,16,12,6,8,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step448477 : Forces 13 101 17 [1,10,9,4,0,12,6,8,7,16,3,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step441814 : Forces 13 101 16 [1,10,9,4,0,12,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step448475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425171 : Forces 13 101 15 [1,10,9,4,0,12,6,8,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441814
  decide +kernel

theorem step388695 : Forces 13 101 14 [1,10,9,4,0,12,6,8,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step425171
  decide +kernel

theorem step320495 : Forces 13 101 13 [1,10,9,4,0,12,6,8,7,0,3,2] [] Required := by
  refine advance 2 4 ?_ step388695
  decide +kernel

theorem step320496 : Forces 13 101 13 [1,10,9,4,0,0,6,8,7,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step227267 : Forces 13 101 12 [1,10,9,4,0,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step320493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320494⟩, step320495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149063 : Forces 13 101 11 [1,10,9,4,0,0,6,8,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227267
  decide +kernel

theorem step149064 : Forces 13 101 11 [1,0,9,4,10,0,6,8,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step227268 : Forces 13 101 12 [1,0,9,4,0,10,6,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227269 : Forces 13 101 12 [1,11,9,4,0,10,6,8,7,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step227270 : Forces 13 101 12 [1,0,9,4,11,10,6,8,7,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step227271 : Forces 13 101 12 [1,0,9,4,0,10,6,8,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step149065 : Forces 13 101 11 [1,0,9,4,0,10,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step227268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227269⟩, True.intro⟩, True.intro⟩, step227270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149066 : Forces 13 101 11 [1,0,9,4,0,0,6,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87275 : Forces 13 101 10 [1,0,9,4,0,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step149062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149063⟩, True.intro⟩, True.intro⟩, step149064⟩, step149065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87276 : Forces 13 101 10 [1,0,0,4,9,0,6,8,7,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87277 : Forces 13 101 10 [1,0,0,4,0,9,6,8,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87278 : Forces 13 101 10 [1,0,0,4,0,0,6,8,7,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42193 : Forces 13 101 9 [1,0,0,4,0,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step87273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87274⟩, step87275⟩, True.intro⟩, step87276⟩, step87277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42194 : Forces 13 101 9 [1,0,0,4,0,0,6,0,7,8,3,2] [] Required := by
  refine priced 9999 [(645,p 0xc9483933c72905922082),(484,p 0xa92838f3c72905922082),(161,p 0x992838f3452905922082),(484,p 0x10840f34529048a1082)] ?_
  decide +kernel

theorem step19104 : Forces 13 101 8 [1,0,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step42188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42189⟩, step42190⟩, True.intro⟩, step42191⟩, step42192⟩, True.intro⟩, step42193⟩, True.intro⟩, step42194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42195 : Forces 13 101 9 [1,0,0,4,0,0,6,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step227272 : Forces 13 101 12 [1,8,0,4,0,0,6,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step227273 : Forces 13 101 12 [1,8,11,4,0,0,6,0,0,7,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c79a2948),(1666,p 0x1344841c79a2948)] ?_
  decide +kernel

theorem step227274 : Forces 13 101 12 [1,8,0,4,11,0,6,0,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step388696 : Forces 13 101 14 [1,8,0,4,0,11,6,0,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step388697 : Forces 13 101 14 [1,8,13,4,0,11,6,0,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step388698 : Forces 13 101 14 [1,8,0,4,13,11,6,0,0,7,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step425172 : Forces 13 101 15 [1,8,0,4,0,11,6,13,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441815 : Forces 13 101 16 [1,8,14,4,0,11,6,13,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step441816 : Forces 13 101 16 [1,8,14,4,15,11,6,13,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step441817 : Forces 13 101 16 [1,8,14,4,0,11,6,13,15,7,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step425173 : Forces 13 101 15 [1,8,14,4,0,11,6,13,0,7,3,2] [] Required := by
  refine splitGap ?_ step441815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441818 : Forces 13 101 16 [1,8,0,4,14,11,6,13,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441819 : Forces 13 101 16 [1,8,15,4,14,11,6,13,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441820 : Forces 13 101 16 [1,8,0,4,14,11,6,13,15,7,3,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step425174 : Forces 13 101 15 [1,8,0,4,14,11,6,13,0,7,3,2] [] Required := by
  refine splitGap ?_ step441818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441821 : Forces 13 101 16 [1,8,0,4,0,11,6,13,14,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441822 : Forces 13 101 16 [1,8,15,4,0,11,6,13,14,7,3,2] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step441823 : Forces 13 101 16 [1,8,0,4,15,11,6,13,14,7,3,2] [] Required := by
  refine collision 4 6 8 12 26 ?_
  decide +kernel

theorem step425175 : Forces 13 101 15 [1,8,0,4,0,11,6,13,14,7,3,2] [] Required := by
  refine splitGap ?_ step441821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441822⟩, True.intro⟩, step441823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388699 : Forces 13 101 14 [1,8,0,4,0,11,6,13,0,7,3,2] [] Required := by
  refine splitGap ?_ step425172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425173⟩, True.intro⟩, step425174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425176 : Forces 13 101 15 [1,8,0,4,0,11,6,0,13,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step425177 : Forces 13 101 15 [1,8,14,4,0,11,6,0,13,7,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step425178 : Forces 13 101 15 [1,8,0,4,14,11,6,0,13,7,3,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step425179 : Forces 13 101 15 [1,8,0,4,0,11,6,14,13,7,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step388700 : Forces 13 101 14 [1,8,0,4,0,11,6,0,13,7,3,2] [] Required := by
  refine splitGap ?_ step425176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425177⟩, True.intro⟩, step425178⟩, True.intro⟩, True.intro⟩, step425179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320497 : Forces 13 101 13 [1,8,0,4,0,11,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step388696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388697⟩, True.intro⟩, step388698⟩, True.intro⟩, True.intro⟩, step388699⟩, step388700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227275 : Forces 13 101 12 [1,8,0,4,0,11,6,0,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step320497
  decide +kernel

theorem step388701 : Forces 13 101 14 [1,8,0,4,0,0,6,11,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step388702 : Forces 13 101 14 [1,8,13,4,0,0,6,11,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step388703 : Forces 13 101 14 [1,8,0,4,13,0,6,11,0,7,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step425180 : Forces 13 101 15 [1,8,0,4,0,13,6,11,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441824 : Forces 13 101 16 [1,8,14,4,0,13,6,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step441825 : Forces 13 101 16 [1,8,14,4,15,13,6,11,0,7,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step441826 : Forces 13 101 16 [1,8,14,4,0,13,6,11,15,7,3,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step425181 : Forces 13 101 15 [1,8,14,4,0,13,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step441824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441827 : Forces 13 101 16 [1,8,0,4,14,13,6,11,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441828 : Forces 13 101 16 [1,8,15,4,14,13,6,11,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step441829 : Forces 13 101 16 [1,8,0,4,14,13,6,11,15,7,3,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step425182 : Forces 13 101 15 [1,8,0,4,14,13,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step441827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441830 : Forces 13 101 16 [1,8,0,4,0,13,6,11,14,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step441831 : Forces 13 101 16 [1,8,15,4,0,13,6,11,14,7,3,2] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step441832 : Forces 13 101 16 [1,8,0,4,15,13,6,11,14,7,3,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step425183 : Forces 13 101 15 [1,8,0,4,0,13,6,11,14,7,3,2] [] Required := by
  refine splitGap ?_ step441830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441831⟩, True.intro⟩, step441832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388704 : Forces 13 101 14 [1,8,0,4,0,13,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step425180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425181⟩, True.intro⟩, step425182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425184 : Forces 13 101 15 [1,8,0,4,0,0,6,11,13,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step425185 : Forces 13 101 15 [1,8,14,4,0,0,6,11,13,7,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step441833 : Forces 13 101 16 [1,8,0,4,14,0,6,11,13,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441834 : Forces 13 101 16 [1,8,15,4,14,0,6,11,13,7,3,2] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step448478 : Forces 13 101 17 [1,8,0,4,14,15,6,11,13,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448479 : Forces 13 101 17 [1,8,16,4,14,15,6,11,13,7,3,2] [] Required := by
  refine collision 0 3 8 12 25 ?_
  decide +kernel

theorem step441835 : Forces 13 101 16 [1,8,0,4,14,15,6,11,13,7,3,2] [] Required := by
  refine splitGap ?_ step448478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425186 : Forces 13 101 15 [1,8,0,4,14,0,6,11,13,7,3,2] [] Required := by
  refine splitGap ?_ step441833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441834⟩, True.intro⟩, True.intro⟩, step441835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425187 : Forces 13 101 15 [1,8,0,4,0,14,6,11,13,7,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step388705 : Forces 13 101 14 [1,8,0,4,0,0,6,11,13,7,3,2] [] Required := by
  refine splitGap ?_ step425184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425185⟩, True.intro⟩, step425186⟩, step425187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320498 : Forces 13 101 13 [1,8,0,4,0,0,6,11,0,7,3,2] [] Required := by
  refine splitGap ?_ step388701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388702⟩, True.intro⟩, step388703⟩, step388704⟩, True.intro⟩, True.intro⟩, step388705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227276 : Forces 13 101 12 [1,8,0,4,0,0,6,11,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step320498
  decide +kernel

theorem step388706 : Forces 13 101 14 [1,8,0,4,0,0,6,0,11,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step388707 : Forces 13 101 14 [1,8,13,4,0,0,6,0,11,7,3,2] [] Required := by
  refine collision 1 3 8 11 21 ?_
  decide +kernel

theorem step425188 : Forces 13 101 15 [1,8,0,4,13,0,6,0,11,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step425189 : Forces 13 101 15 [1,8,14,4,13,0,6,0,11,7,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step441836 : Forces 13 101 16 [1,8,0,4,13,14,6,0,11,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step441837 : Forces 13 101 16 [1,8,15,4,13,14,6,0,11,7,3,2] [] Required := by
  refine collision 1 3 8 12 23 ?_
  decide +kernel

theorem step441838 : Forces 13 101 16 [1,8,0,4,13,14,6,15,11,7,3,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step425190 : Forces 13 101 15 [1,8,0,4,13,14,6,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step441836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425191 : Forces 13 101 15 [1,8,0,4,13,0,6,14,11,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x398c24318818c2)] ?_
  decide +kernel

theorem step388708 : Forces 13 101 14 [1,8,0,4,13,0,6,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step425188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425189⟩, True.intro⟩, True.intro⟩, step425190⟩, True.intro⟩, step425191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425192 : Forces 13 101 15 [1,8,0,4,0,13,6,0,11,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step425193 : Forces 13 101 15 [1,8,14,4,0,13,6,0,11,7,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step425194 : Forces 13 101 15 [1,8,0,4,14,13,6,0,11,7,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step425195 : Forces 13 101 15 [1,8,0,4,0,13,6,14,11,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x16294824318818c2)] ?_
  decide +kernel

theorem step388709 : Forces 13 101 14 [1,8,0,4,0,13,6,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step425192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425193⟩, True.intro⟩, step425194⟩, True.intro⟩, True.intro⟩, step425195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388710 : Forces 13 101 14 [1,8,0,4,0,0,6,13,11,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x796294824318818c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step320499 : Forces 13 101 13 [1,8,0,4,0,0,6,0,11,7,3,2] [] Required := by
  refine splitGap ?_ step388706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step388707⟩, True.intro⟩, step388708⟩, step388709⟩, True.intro⟩, step388710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227277 : Forces 13 101 12 [1,8,0,4,0,0,6,0,11,7,3,2] [] Required := by
  refine advance 9 12 ?_ step320499
  decide +kernel

theorem step149067 : Forces 13 101 11 [1,8,0,4,0,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step227272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227273⟩, True.intro⟩, step227274⟩, step227275⟩, True.intro⟩, step227276⟩, step227277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87279 : Forces 13 101 10 [1,8,0,4,0,0,6,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step149067
  decide +kernel

theorem step42196 : Forces 13 101 9 [1,8,0,4,0,0,6,0,0,7,3,2] [] Required := by
  refine advance 0 2 ?_ step87279
  decide +kernel

theorem step42197 : Forces 13 101 9 [1,0,8,4,0,0,6,0,0,7,3,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step42198 : Forces 13 101 9 [1,0,0,4,8,0,6,0,0,7,3,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step87280 : Forces 13 101 10 [1,0,0,4,0,8,6,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step87281 : Forces 13 101 10 [1,9,0,4,0,8,6,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step87282 : Forces 13 101 10 [1,0,9,4,0,8,6,0,0,7,3,2] [] Required := by
  refine priced 16 [(1,p 0xcae4a0e21061e394818a3122082),(1,p 0xca6420e21061e314814a3122082),(2,p 0x9a2420e14a50a1082),(1,p 0x264210)] ?_
  decide +kernel

theorem step87283 : Forces 13 101 10 [1,0,0,4,9,8,6,0,0,7,3,2] [] Required := by
  refine priced 9998 [(517,p 0x65931071083084146962882),(345,p 0x1944841c58e1882),(862,p 0x1544841c48a1082),(690,p 0x4c842038a1082),(689,p 0x842038a1082)] ?_
  decide +kernel

theorem step87284 : Forces 13 101 10 [1,0,0,4,0,8,6,9,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c524c4482906962882),(2,p 0x4a522c529048a1082),(2,p 0x12948529448a1082),(2,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step87285 : Forces 13 101 10 [1,0,0,4,0,8,6,0,9,7,3,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c420c3c62904922082),(1,p 0x26420e34529048a1082)] ?_
  decide +kernel

theorem step42199 : Forces 13 101 9 [1,0,0,4,0,8,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step87280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87281⟩, step87282⟩, True.intro⟩, step87283⟩, True.intro⟩, True.intro⟩, step87284⟩, step87285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42200 : Forces 13 101 9 [1,0,0,4,0,0,6,8,0,7,3,2] [] Required := by
  refine priced 16 [(1,p 0x1931281693913c72905922082),(4,p 0x12948f2c529048a1082),(1,p 0x4a5234529438a1082)] ?_
  decide +kernel

theorem step42201 : Forces 13 101 9 [1,0,0,4,0,0,6,0,8,7,3,2] [] Required := by
  refine priced 9999 [(645,p 0xc9483933c72905922082),(484,p 0xa92838f3c72905922082),(161,p 0x992838f3452905922082),(484,p 0x10840f34529048a1082)] ?_
  decide +kernel

theorem step19105 : Forces 13 101 8 [1,0,0,4,0,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step42195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42196⟩, step42197⟩, True.intro⟩, step42198⟩, step42199⟩, True.intro⟩, step42200⟩, step42201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19106 : Forces 13 101 8 [1,0,0,4,0,0,0,6,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

end Pure13L101
