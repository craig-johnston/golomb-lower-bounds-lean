import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39261 : Forces 14 118 11 [1,6,0,0,0,0,4,0,8,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step39262 : Forces 14 118 11 [1,6,10,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(286,p 0x36629254941c89e58a41842082102),(1143,p 0x3652924c941c79e58841842082102),(571,p 0x14a51325071e5922106),(1429,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step74952 : Forces 14 118 12 [1,6,0,10,0,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step74953 : Forces 14 118 12 [1,6,11,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c941c79e2948)] ?_
  decide +kernel

theorem step155417 : Forces 14 118 14 [1,6,0,10,11,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179471 : Forces 14 118 16 [1,6,13,10,11,0,4,0,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step179472 : Forces 14 118 16 [1,6,13,10,11,15,4,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step179473 : Forces 14 118 16 [1,6,13,10,11,0,4,15,8,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step179474 : Forces 14 118 16 [1,6,13,10,11,0,4,0,8,15,9,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step171105 : Forces 14 118 15 [1,6,13,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179472⟩, True.intro⟩, step179473⟩, True.intro⟩, step179474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155418 : Forces 14 118 14 [1,6,13,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171105
  decide +kernel

theorem step179475 : Forces 14 118 16 [1,6,0,10,11,13,4,0,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179476 : Forces 14 118 16 [1,6,15,10,11,13,4,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step184205 : Forces 14 118 17 [1,6,0,10,11,13,4,15,8,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184206 : Forces 14 118 17 [1,6,16,10,11,13,4,15,8,0,9,3,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step184207 : Forces 14 118 17 [1,6,0,10,11,13,4,15,8,16,9,3,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step179477 : Forces 14 118 16 [1,6,0,10,11,13,4,15,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step184205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179478 : Forces 14 118 16 [1,6,0,10,11,13,4,0,8,15,9,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step171106 : Forces 14 118 15 [1,6,0,10,11,13,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179477⟩, True.intro⟩, step179478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155419 : Forces 14 118 14 [1,6,0,10,11,13,4,0,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171106
  decide +kernel

theorem step155420 : Forces 14 118 14 [1,6,0,10,11,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step155421 : Forces 14 118 14 [1,6,0,10,11,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step122443 : Forces 14 118 13 [1,6,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step155417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155418⟩, True.intro⟩, True.intro⟩, step155419⟩, True.intro⟩, step155420⟩, True.intro⟩, step155421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74954 : Forces 14 118 12 [1,6,0,10,11,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step122443
  decide +kernel

theorem step74955 : Forces 14 118 12 [1,6,0,10,0,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step74956 : Forces 14 118 12 [1,6,0,10,0,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step74957 : Forces 14 118 12 [1,6,0,10,0,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39263 : Forces 14 118 11 [1,6,0,10,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step74952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74953⟩, True.intro⟩, step74954⟩, step74955⟩, True.intro⟩, step74956⟩, True.intro⟩, step74957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74958 : Forces 14 118 12 [1,6,0,0,10,0,4,0,8,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step74959 : Forces 14 118 12 [1,6,11,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b2d49264a0e3c731458a41842082102),(2,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step155422 : Forces 14 118 14 [1,6,0,11,10,0,4,0,8,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179479 : Forces 14 118 16 [1,6,13,11,10,0,4,0,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step179480 : Forces 14 118 16 [1,6,13,11,10,15,4,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step179481 : Forces 14 118 16 [1,6,13,11,10,0,4,15,8,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step179482 : Forces 14 118 16 [1,6,13,11,10,0,4,0,8,15,9,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step171107 : Forces 14 118 15 [1,6,13,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179480⟩, True.intro⟩, step179481⟩, True.intro⟩, step179482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155423 : Forces 14 118 14 [1,6,13,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171107
  decide +kernel

theorem step179483 : Forces 14 118 16 [1,6,0,11,10,13,4,0,8,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179484 : Forces 14 118 16 [1,6,15,11,10,13,4,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step179485 : Forces 14 118 16 [1,6,0,11,10,13,4,15,8,0,9,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step179486 : Forces 14 118 16 [1,6,0,11,10,13,4,0,8,15,9,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step171108 : Forces 14 118 15 [1,6,0,11,10,13,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step179483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179485⟩, True.intro⟩, step179486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155424 : Forces 14 118 14 [1,6,0,11,10,13,4,0,8,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step171108
  decide +kernel

theorem step155425 : Forces 14 118 14 [1,6,0,11,10,0,4,13,8,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step155426 : Forces 14 118 14 [1,6,0,11,10,0,4,0,8,13,9,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step122444 : Forces 14 118 13 [1,6,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step155422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155423⟩, True.intro⟩, True.intro⟩, step155424⟩, True.intro⟩, step155425⟩, True.intro⟩, step155426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74960 : Forces 14 118 12 [1,6,0,11,10,0,4,0,8,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step122444
  decide +kernel

theorem step74961 : Forces 14 118 12 [1,6,0,0,10,11,4,0,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step74962 : Forces 14 118 12 [1,6,0,0,10,0,4,11,8,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step74963 : Forces 14 118 12 [1,6,0,0,10,0,4,0,8,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39264 : Forces 14 118 11 [1,6,0,0,10,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step74958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74959⟩, step74960⟩, True.intro⟩, step74961⟩, True.intro⟩, step74962⟩, True.intro⟩, step74963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39265 : Forces 14 118 11 [1,6,0,0,0,10,4,0,8,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step39266 : Forces 14 118 11 [1,6,0,0,0,0,4,10,8,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step39267 : Forces 14 118 11 [1,6,0,0,0,0,4,0,8,10,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step21067 : Forces 14 118 10 [1,6,0,0,0,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step39261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39262⟩, step39263⟩, step39264⟩, step39265⟩, True.intro⟩, step39266⟩, True.intro⟩, step39267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21068 : Forces 14 118 10 [1,6,0,0,0,0,4,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step39268 : Forces 14 118 11 [1,6,9,0,0,0,4,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step74964 : Forces 14 118 12 [1,6,9,10,0,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4d11ca40c51852882942),(2,p 0xd9ab51554941c89e3148),(2,p 0x6ad64d321071e314a)] ?_
  decide +kernel

theorem step74965 : Forces 14 118 12 [1,6,9,10,11,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step74966 : Forces 14 118 12 [1,6,9,10,0,11,4,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74967 : Forces 14 118 12 [1,6,9,10,0,0,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step74968 : Forces 14 118 12 [1,6,9,10,0,0,4,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step74969 : Forces 14 118 12 [1,6,9,10,0,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39269 : Forces 14 118 11 [1,6,9,10,0,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step74964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74965⟩, step74966⟩, True.intro⟩, step74967⟩, step74968⟩, True.intro⟩, step74969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74970 : Forces 14 118 12 [1,6,9,0,10,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step74971 : Forces 14 118 12 [1,6,9,11,10,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step74972 : Forces 14 118 12 [1,6,9,0,10,11,4,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74973 : Forces 14 118 12 [1,6,9,0,10,0,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122445 : Forces 14 118 13 [1,6,9,0,10,0,4,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122446 : Forces 14 118 13 [1,6,9,12,10,0,4,0,11,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122447 : Forces 14 118 13 [1,6,9,0,10,12,4,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122448 : Forces 14 118 13 [1,6,9,0,10,0,4,12,11,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122449 : Forces 14 118 13 [1,6,9,0,10,0,4,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74974 : Forces 14 118 12 [1,6,9,0,10,0,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122446⟩, True.intro⟩, step122447⟩, True.intro⟩, step122448⟩, True.intro⟩, True.intro⟩, step122449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74975 : Forces 14 118 12 [1,6,9,0,10,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39270 : Forces 14 118 11 [1,6,9,0,10,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step74970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74971⟩, True.intro⟩, step74972⟩, True.intro⟩, step74973⟩, step74974⟩, True.intro⟩, step74975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74976 : Forces 14 118 12 [1,6,9,0,0,10,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step122450 : Forces 14 118 13 [1,6,9,11,0,10,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step122451 : Forces 14 118 13 [1,6,9,11,12,10,4,0,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step122452 : Forces 14 118 13 [1,6,9,11,0,10,4,12,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122453 : Forces 14 118 13 [1,6,9,11,0,10,4,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step122454 : Forces 14 118 13 [1,6,9,11,0,10,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74977 : Forces 14 118 12 [1,6,9,11,0,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122451⟩, True.intro⟩, True.intro⟩, step122452⟩, step122453⟩, True.intro⟩, step122454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122455 : Forces 14 118 13 [1,6,9,0,11,10,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122456 : Forces 14 118 13 [1,6,9,12,11,10,4,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122457 : Forces 14 118 13 [1,6,9,0,11,10,4,12,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155427 : Forces 14 118 14 [1,6,9,0,11,10,4,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155428 : Forces 14 118 14 [1,6,9,13,11,10,4,0,12,8,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step155429 : Forces 14 118 14 [1,6,9,0,11,10,4,13,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step155430 : Forces 14 118 14 [1,6,9,0,11,10,4,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122458 : Forces 14 118 13 [1,6,9,0,11,10,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step155427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155429⟩, True.intro⟩, True.intro⟩, step155430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122459 : Forces 14 118 13 [1,6,9,0,11,10,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74978 : Forces 14 118 12 [1,6,9,0,11,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122457⟩, step122458⟩, True.intro⟩, step122459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74979 : Forces 14 118 12 [1,6,9,0,0,10,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122460 : Forces 14 118 13 [1,6,9,0,0,10,4,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155431 : Forces 14 118 14 [1,6,9,12,0,10,4,0,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step155432 : Forces 14 118 14 [1,6,9,12,13,10,4,0,11,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step155433 : Forces 14 118 14 [1,6,9,12,0,10,4,13,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step155434 : Forces 14 118 14 [1,6,9,12,0,10,4,0,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122461 : Forces 14 118 13 [1,6,9,12,0,10,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step155431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155432⟩, True.intro⟩, True.intro⟩, step155433⟩, True.intro⟩, True.intro⟩, step155434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155435 : Forces 14 118 14 [1,6,9,0,12,10,4,0,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155436 : Forces 14 118 14 [1,6,9,13,12,10,4,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step186691 : Forces 14 118 19 [1,6,9,0,12,10,4,13,11,8,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186692 : Forces 14 118 19 [1,6,9,18,12,10,4,13,11,8,0,3,2] [] Required := by
  refine collision 0 5 5 10 46 ?_
  decide +kernel

theorem step186693 : Forces 14 118 19 [1,6,9,0,12,10,4,13,11,8,18,3,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step186112 : Forces 14 118 18 [1,6,9,0,12,10,4,13,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step186691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184208 : Forces 14 118 17 [1,6,9,0,12,10,4,13,11,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step186112
  decide +kernel

theorem step179487 : Forces 14 118 16 [1,6,9,0,12,10,4,13,11,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184208
  decide +kernel

theorem step171109 : Forces 14 118 15 [1,6,9,0,12,10,4,13,11,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179487
  decide +kernel

theorem step155437 : Forces 14 118 14 [1,6,9,0,12,10,4,13,11,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step171109
  decide +kernel

theorem step155438 : Forces 14 118 14 [1,6,9,0,12,10,4,0,11,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122462 : Forces 14 118 13 [1,6,9,0,12,10,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step155435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155437⟩, True.intro⟩, True.intro⟩, step155438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122463 : Forces 14 118 13 [1,6,9,0,0,10,4,12,11,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122464 : Forces 14 118 13 [1,6,9,0,0,10,4,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74980 : Forces 14 118 12 [1,6,9,0,0,10,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122461⟩, step122462⟩, True.intro⟩, True.intro⟩, step122463⟩, True.intro⟩, True.intro⟩, step122464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74981 : Forces 14 118 12 [1,6,9,0,0,10,4,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39271 : Forces 14 118 11 [1,6,9,0,0,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step74976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74977⟩, step74978⟩, True.intro⟩, True.intro⟩, step74979⟩, step74980⟩, True.intro⟩, step74981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74982 : Forces 14 118 12 [1,6,9,0,0,0,4,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step74983 : Forces 14 118 12 [1,6,9,11,0,0,4,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step122465 : Forces 14 118 13 [1,6,9,0,11,0,4,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122466 : Forces 14 118 13 [1,6,9,12,11,0,4,10,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122467 : Forces 14 118 13 [1,6,9,0,11,12,4,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122468 : Forces 14 118 13 [1,6,9,0,11,0,4,10,12,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad444731458a41842082102),(834,p 0x366ad444731458841842082102),(833,p 0x73182108)] ?_
  decide +kernel

theorem step122469 : Forces 14 118 13 [1,6,9,0,11,0,4,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74984 : Forces 14 118 12 [1,6,9,0,11,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122466⟩, True.intro⟩, step122467⟩, True.intro⟩, True.intro⟩, step122468⟩, True.intro⟩, step122469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74985 : Forces 14 118 12 [1,6,9,0,0,11,4,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74986 : Forces 14 118 12 [1,6,9,0,0,0,4,10,11,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a89a258a41842082102),(834,p 0x6cd5a889e58a41842082102)] ?_
  decide +kernel

theorem step74987 : Forces 14 118 12 [1,6,9,0,0,0,4,10,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39272 : Forces 14 118 11 [1,6,9,0,0,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step74982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74983⟩, step74984⟩, step74985⟩, True.intro⟩, True.intro⟩, step74986⟩, True.intro⟩, step74987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74988 : Forces 14 118 12 [1,6,9,0,0,0,4,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step122470 : Forces 14 118 13 [1,6,9,11,0,0,4,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4d11ca40c51852882942),(2,p 0x366ad454941c89e3148),(2,p 0x1ab59321071e314a)] ?_
  decide +kernel

theorem step122471 : Forces 14 118 13 [1,6,9,11,12,0,4,0,10,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122472 : Forces 14 118 13 [1,6,9,11,0,12,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122473 : Forces 14 118 13 [1,6,9,11,0,0,4,12,10,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step122474 : Forces 14 118 13 [1,6,9,11,0,0,4,0,10,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74989 : Forces 14 118 12 [1,6,9,11,0,0,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step122470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122471⟩, step122472⟩, True.intro⟩, step122473⟩, True.intro⟩, True.intro⟩, step122474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122475 : Forces 14 118 13 [1,6,9,0,11,0,4,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122476 : Forces 14 118 13 [1,6,9,12,11,0,4,0,10,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122477 : Forces 14 118 13 [1,6,9,0,11,12,4,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122478 : Forces 14 118 13 [1,6,9,0,11,0,4,12,10,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122479 : Forces 14 118 13 [1,6,9,0,11,0,4,0,10,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74990 : Forces 14 118 12 [1,6,9,0,11,0,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step122475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122476⟩, True.intro⟩, step122477⟩, True.intro⟩, step122478⟩, True.intro⟩, True.intro⟩, step122479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74991 : Forces 14 118 12 [1,6,9,0,0,11,4,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74992 : Forces 14 118 12 [1,6,9,0,0,0,4,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step74993 : Forces 14 118 12 [1,6,9,0,0,0,4,0,10,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39273 : Forces 14 118 11 [1,6,9,0,0,0,4,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step74988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74989⟩, step74990⟩, step74991⟩, True.intro⟩, step74992⟩, True.intro⟩, True.intro⟩, step74993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39274 : Forces 14 118 11 [1,6,9,0,0,0,4,0,0,8,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21069 : Forces 14 118 10 [1,6,9,0,0,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39269⟩, step39270⟩, step39271⟩, True.intro⟩, step39272⟩, step39273⟩, True.intro⟩, step39274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39275 : Forces 14 118 11 [1,6,0,9,0,0,4,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step74994 : Forces 14 118 12 [1,6,10,9,0,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4d11ca40c51852882942),(2,p 0xd9ab51554941c89e3148),(2,p 0x6ad64d321071e314a)] ?_
  decide +kernel

theorem step74995 : Forces 14 118 12 [1,6,10,9,11,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step122480 : Forces 14 118 13 [1,6,10,9,0,11,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step122481 : Forces 14 118 13 [1,6,10,9,12,11,4,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step122482 : Forces 14 118 13 [1,6,10,9,0,11,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155439 : Forces 14 118 14 [1,6,10,9,0,11,4,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step155440 : Forces 14 118 14 [1,6,10,9,13,11,4,0,12,8,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a94838a418420a),(715,p 0x3662d44c841c420c)] ?_
  decide +kernel

theorem step155441 : Forces 14 118 14 [1,6,10,9,0,11,4,13,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step155442 : Forces 14 118 14 [1,6,10,9,0,11,4,0,12,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122483 : Forces 14 118 13 [1,6,10,9,0,11,4,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step155439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155440⟩, True.intro⟩, True.intro⟩, step155441⟩, True.intro⟩, True.intro⟩, step155442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122484 : Forces 14 118 13 [1,6,10,9,0,11,4,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74996 : Forces 14 118 12 [1,6,10,9,0,11,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122481⟩, True.intro⟩, True.intro⟩, step122482⟩, step122483⟩, True.intro⟩, step122484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74997 : Forces 14 118 12 [1,6,10,9,0,0,4,11,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step74998 : Forces 14 118 12 [1,6,10,9,0,0,4,0,11,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step74999 : Forces 14 118 12 [1,6,10,9,0,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39276 : Forces 14 118 11 [1,6,10,9,0,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step74994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74995⟩, step74996⟩, True.intro⟩, step74997⟩, step74998⟩, True.intro⟩, step74999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39277 : Forces 14 118 11 [1,6,0,9,10,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step75000 : Forces 14 118 12 [1,6,0,9,0,10,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122485 : Forces 14 118 13 [1,6,11,9,0,10,4,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step122486 : Forces 14 118 13 [1,6,11,9,12,10,4,0,0,8,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step122487 : Forces 14 118 13 [1,6,11,9,0,10,4,12,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step122488 : Forces 14 118 13 [1,6,11,9,0,10,4,0,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step122489 : Forces 14 118 13 [1,6,11,9,0,10,4,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75001 : Forces 14 118 12 [1,6,11,9,0,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122486⟩, True.intro⟩, True.intro⟩, step122487⟩, step122488⟩, True.intro⟩, step122489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75002 : Forces 14 118 12 [1,6,0,9,11,10,4,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step75003 : Forces 14 118 12 [1,6,0,9,0,10,4,11,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step122490 : Forces 14 118 13 [1,6,0,9,0,10,4,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122491 : Forces 14 118 13 [1,6,12,9,0,10,4,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122492 : Forces 14 118 13 [1,6,0,9,12,10,4,0,11,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122493 : Forces 14 118 13 [1,6,0,9,0,10,4,12,11,8,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step122494 : Forces 14 118 13 [1,6,0,9,0,10,4,0,11,8,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step75004 : Forces 14 118 12 [1,6,0,9,0,10,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step122490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122491⟩, True.intro⟩, step122492⟩, True.intro⟩, True.intro⟩, step122493⟩, True.intro⟩, True.intro⟩, step122494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75005 : Forces 14 118 12 [1,6,0,9,0,10,4,0,0,8,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39278 : Forces 14 118 11 [1,6,0,9,0,10,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75001⟩, True.intro⟩, step75002⟩, True.intro⟩, True.intro⟩, step75003⟩, step75004⟩, True.intro⟩, step75005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75006 : Forces 14 118 12 [1,6,0,9,0,0,4,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step75007 : Forces 14 118 12 [1,6,11,9,0,0,4,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step122495 : Forces 14 118 13 [1,6,0,9,11,0,4,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step122496 : Forces 14 118 13 [1,6,12,9,11,0,4,10,0,8,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x366ad464a4a0524e4483143988),(454,p 0x366ad464a4a0524e4483143188),(455,p 0x366ad454a4a0524e4483143188)] ?_
  decide +kernel

theorem step122497 : Forces 14 118 13 [1,6,0,9,11,12,4,10,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step122498 : Forces 14 118 13 [1,6,0,9,11,0,4,10,12,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step122499 : Forces 14 118 13 [1,6,0,9,11,0,4,10,0,8,12,3,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step75008 : Forces 14 118 12 [1,6,0,9,11,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122496⟩, True.intro⟩, True.intro⟩, step122497⟩, True.intro⟩, True.intro⟩, step122498⟩, True.intro⟩, step122499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75009 : Forces 14 118 12 [1,6,0,9,0,11,4,10,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step75010 : Forces 14 118 12 [1,6,0,9,0,0,4,10,11,8,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step75011 : Forces 14 118 12 [1,6,0,9,0,0,4,10,0,8,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39279 : Forces 14 118 11 [1,6,0,9,0,0,4,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75007⟩, True.intro⟩, step75008⟩, step75009⟩, True.intro⟩, True.intro⟩, step75010⟩, True.intro⟩, step75011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39280 : Forces 14 118 11 [1,6,0,9,0,0,4,0,10,8,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step39281 : Forces 14 118 11 [1,6,0,9,0,0,4,0,0,8,10,3,2] [] Required := by
  refine priced 10001 [(278,p 0x1b54a41c8a239482c518828c2),(555,p 0x1b54a41c8a239482c418820c2),(556,p 0x154c941c89e294824418820c2),(278,p 0x26890838f2c529018c6)] ?_
  decide +kernel

theorem step21070 : Forces 14 118 10 [1,6,0,9,0,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step39275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39276⟩, True.intro⟩, step39277⟩, step39278⟩, True.intro⟩, step39279⟩, step39280⟩, True.intro⟩, step39281⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
