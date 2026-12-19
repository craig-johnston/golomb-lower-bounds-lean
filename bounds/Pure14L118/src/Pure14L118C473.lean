import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32442 : Forces 14 118 11 [1,3,0,0,0,0,6,0,8,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step60978 : Forces 14 118 12 [1,3,10,0,0,0,6,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step60979 : Forces 14 118 12 [1,3,10,11,0,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step105309 : Forces 14 118 13 [1,3,10,0,11,0,6,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105310 : Forces 14 118 13 [1,3,10,12,11,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step176607 : Forces 14 118 16 [1,3,10,0,11,12,6,0,8,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176608 : Forces 14 118 16 [1,3,10,15,11,12,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step176609 : Forces 14 118 16 [1,3,10,0,11,12,6,15,8,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step176610 : Forces 14 118 16 [1,3,10,0,11,12,6,0,8,9,15,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step166336 : Forces 14 118 15 [1,3,10,0,11,12,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step176607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176609⟩, True.intro⟩, True.intro⟩, step176610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145137 : Forces 14 118 14 [1,3,10,0,11,12,6,0,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166336
  decide +kernel

theorem step105311 : Forces 14 118 13 [1,3,10,0,11,12,6,0,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145137
  decide +kernel

theorem step176611 : Forces 14 118 16 [1,3,10,0,11,0,6,12,8,9,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176612 : Forces 14 118 16 [1,3,10,15,11,0,6,12,8,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step176613 : Forces 14 118 16 [1,3,10,0,11,15,6,12,8,9,0,5,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step176614 : Forces 14 118 16 [1,3,10,0,11,0,6,12,8,9,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166337 : Forces 14 118 15 [1,3,10,0,11,0,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step176611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176612⟩, True.intro⟩, step176613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145138 : Forces 14 118 14 [1,3,10,0,11,0,6,12,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166337
  decide +kernel

theorem step105312 : Forces 14 118 13 [1,3,10,0,11,0,6,12,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step145138
  decide +kernel

theorem step105313 : Forces 14 118 13 [1,3,10,0,11,0,6,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60980 : Forces 14 118 12 [1,3,10,0,11,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105310⟩, True.intro⟩, step105311⟩, True.intro⟩, step105312⟩, True.intro⟩, True.intro⟩, step105313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60981 : Forces 14 118 12 [1,3,10,0,0,11,6,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step60982 : Forces 14 118 12 [1,3,10,0,0,0,6,11,8,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step60983 : Forces 14 118 12 [1,3,10,0,0,0,6,0,8,9,11,5,2] [] Required := by
  refine priced 10000 [(566,p 0x54a41c9a278a41852082902),(189,p 0x54a41c99e78a41842082102),(283,p 0x4c941c89e58841842082102),(94,p 0x132507227962106),(377,p 0x1325071e7962106)] ?_
  decide +kernel

theorem step32443 : Forces 14 118 11 [1,3,10,0,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60979⟩, step60980⟩, step60981⟩, True.intro⟩, step60982⟩, True.intro⟩, True.intro⟩, step60983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60984 : Forces 14 118 12 [1,3,0,10,0,0,6,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step105314 : Forces 14 118 13 [1,3,11,10,0,0,6,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4d11ca40c51852882942),(2,p 0x366ad454941c89e3148),(2,p 0x1ab59321071e314a)] ?_
  decide +kernel

theorem step105315 : Forces 14 118 13 [1,3,11,10,12,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step145139 : Forces 14 118 14 [1,3,11,10,0,12,6,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step145140 : Forces 14 118 14 [1,3,11,10,13,12,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 4 6 25 ?_
  decide +kernel

theorem step145141 : Forces 14 118 14 [1,3,11,10,0,12,6,13,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step145142 : Forces 14 118 14 [1,3,11,10,0,12,6,0,8,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105316 : Forces 14 118 13 [1,3,11,10,0,12,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step145139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145140⟩, True.intro⟩, True.intro⟩, step145141⟩, True.intro⟩, True.intro⟩, step145142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105317 : Forces 14 118 13 [1,3,11,10,0,0,6,12,8,9,0,5,2] [] Required := by
  refine priced 9998 [(263,p 0x6cd5a862d24cf1ca40a51852882942),(263,p 0x6cd5a85ad24cf1ca40a51852882942),(263,p 0x6cd5a85ad244f18a40a51852882942),(1053,p 0x6cb5a889a2948)] ?_
  decide +kernel

theorem step105318 : Forces 14 118 13 [1,3,11,10,0,0,6,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60985 : Forces 14 118 12 [1,3,11,10,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105315⟩, step105316⟩, True.intro⟩, step105317⟩, True.intro⟩, True.intro⟩, step105318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60986 : Forces 14 118 12 [1,3,0,10,11,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60987 : Forces 14 118 12 [1,3,0,10,0,11,6,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step60988 : Forces 14 118 12 [1,3,0,10,0,0,6,11,8,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step60989 : Forces 14 118 12 [1,3,0,10,0,0,6,0,8,9,11,5,2] [] Required := by
  refine priced 9999 [(566,p 0x54a41c9a239482c518828c2),(189,p 0x54a41c99e39482c418820c2),(283,p 0x4c941c89e294824418820c2),(94,p 0x4c941c89e294824318818c2),(377,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step32444 : Forces 14 118 11 [1,3,0,10,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60985⟩, True.intro⟩, step60986⟩, step60987⟩, True.intro⟩, step60988⟩, True.intro⟩, True.intro⟩, step60989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60990 : Forces 14 118 12 [1,3,0,0,10,0,6,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step105319 : Forces 14 118 13 [1,3,11,0,10,0,6,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step105320 : Forces 14 118 13 [1,3,11,12,10,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step145143 : Forces 14 118 14 [1,3,11,0,10,12,6,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145144 : Forces 14 118 14 [1,3,11,13,10,12,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step182530 : Forces 14 118 17 [1,3,11,0,10,12,6,13,8,9,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182531 : Forces 14 118 17 [1,3,11,16,10,12,6,13,8,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step182532 : Forces 14 118 17 [1,3,11,0,10,12,6,13,8,9,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176615 : Forces 14 118 16 [1,3,11,0,10,12,6,13,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step182530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166338 : Forces 14 118 15 [1,3,11,0,10,12,6,13,8,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176615
  decide +kernel

theorem step145145 : Forces 14 118 14 [1,3,11,0,10,12,6,13,8,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166338
  decide +kernel

theorem step145146 : Forces 14 118 14 [1,3,11,0,10,12,6,0,8,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step105321 : Forces 14 118 13 [1,3,11,0,10,12,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step145143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145145⟩, True.intro⟩, True.intro⟩, step145146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145147 : Forces 14 118 14 [1,3,11,0,10,0,6,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step145148 : Forces 14 118 14 [1,3,11,13,10,0,6,12,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c83143988)] ?_
  decide +kernel

theorem step145149 : Forces 14 118 14 [1,3,11,0,10,13,6,12,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145150 : Forces 14 118 14 [1,3,11,0,10,0,6,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105322 : Forces 14 118 13 [1,3,11,0,10,0,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step145147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145148⟩, True.intro⟩, step145149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105323 : Forces 14 118 13 [1,3,11,0,10,0,6,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60991 : Forces 14 118 12 [1,3,11,0,10,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105320⟩, True.intro⟩, step105321⟩, True.intro⟩, step105322⟩, True.intro⟩, True.intro⟩, step105323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60992 : Forces 14 118 12 [1,3,0,11,10,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60993 : Forces 14 118 12 [1,3,0,0,10,11,6,0,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step60994 : Forces 14 118 12 [1,3,0,0,10,0,6,11,8,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step60995 : Forces 14 118 12 [1,3,0,0,10,0,6,0,8,9,11,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32445 : Forces 14 118 11 [1,3,0,0,10,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60991⟩, step60992⟩, True.intro⟩, step60993⟩, True.intro⟩, step60994⟩, True.intro⟩, True.intro⟩, step60995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60996 : Forces 14 118 12 [1,3,0,0,0,10,6,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step105324 : Forces 14 118 13 [1,3,11,0,0,10,6,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step145151 : Forces 14 118 14 [1,3,11,12,0,10,6,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step145152 : Forces 14 118 14 [1,3,11,12,13,10,6,0,8,9,0,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step145153 : Forces 14 118 14 [1,3,11,12,0,10,6,13,8,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step145154 : Forces 14 118 14 [1,3,11,12,0,10,6,0,8,9,13,5,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step105325 : Forces 14 118 13 [1,3,11,12,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step145151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145152⟩, True.intro⟩, True.intro⟩, step145153⟩, True.intro⟩, True.intro⟩, step145154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145155 : Forces 14 118 14 [1,3,11,0,12,10,6,0,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step145156 : Forces 14 118 14 [1,3,11,13,12,10,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step145157 : Forces 14 118 14 [1,3,11,0,12,10,6,13,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step145158 : Forces 14 118 14 [1,3,11,0,12,10,6,0,8,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step105326 : Forces 14 118 13 [1,3,11,0,12,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step145155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145157⟩, True.intro⟩, True.intro⟩, step145158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105327 : Forces 14 118 13 [1,3,11,0,0,10,6,12,8,9,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e58841842082102),(1,p 0x2d6b162108),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step105328 : Forces 14 118 13 [1,3,11,0,0,10,6,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60997 : Forces 14 118 12 [1,3,11,0,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105325⟩, step105326⟩, True.intro⟩, True.intro⟩, step105327⟩, True.intro⟩, True.intro⟩, step105328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105329 : Forces 14 118 13 [1,3,0,11,0,10,6,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105330 : Forces 14 118 13 [1,3,12,11,0,10,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105331 : Forces 14 118 13 [1,3,0,11,12,10,6,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145159 : Forces 14 118 14 [1,3,0,11,0,10,6,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step145160 : Forces 14 118 14 [1,3,13,11,0,10,6,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step145161 : Forces 14 118 14 [1,3,0,11,13,10,6,12,8,9,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step145162 : Forces 14 118 14 [1,3,0,11,0,10,6,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105332 : Forces 14 118 13 [1,3,0,11,0,10,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step145159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145160⟩, True.intro⟩, step145161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105333 : Forces 14 118 13 [1,3,0,11,0,10,6,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60998 : Forces 14 118 12 [1,3,0,11,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105330⟩, True.intro⟩, step105331⟩, True.intro⟩, True.intro⟩, step105332⟩, True.intro⟩, True.intro⟩, step105333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105334 : Forces 14 118 13 [1,3,0,0,11,10,6,0,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step105335 : Forces 14 118 13 [1,3,12,0,11,10,6,0,8,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step105336 : Forces 14 118 13 [1,3,0,12,11,10,6,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145163 : Forces 14 118 14 [1,3,0,0,11,10,6,12,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step145164 : Forces 14 118 14 [1,3,13,0,11,10,6,12,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step145165 : Forces 14 118 14 [1,3,0,13,11,10,6,12,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step145166 : Forces 14 118 14 [1,3,0,0,11,10,6,12,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step105337 : Forces 14 118 13 [1,3,0,0,11,10,6,12,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step145163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145164⟩, step145165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105338 : Forces 14 118 13 [1,3,0,0,11,10,6,0,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60999 : Forces 14 118 12 [1,3,0,0,11,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105335⟩, step105336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105337⟩, True.intro⟩, True.intro⟩, step105338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61000 : Forces 14 118 12 [1,3,0,0,0,10,6,11,8,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step61001 : Forces 14 118 12 [1,3,0,0,0,10,6,0,8,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32446 : Forces 14 118 11 [1,3,0,0,0,10,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step60996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60997⟩, step60998⟩, step60999⟩, True.intro⟩, True.intro⟩, step61000⟩, True.intro⟩, True.intro⟩, step61001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61002 : Forces 14 118 12 [1,3,0,0,0,0,6,10,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41344f34518828c2),(2,p 0xd9ab5113cd24418820c2),(2,p 0x1ab58f3491c318818c2)] ?_
  decide +kernel

theorem step61003 : Forces 14 118 12 [1,3,11,0,0,0,6,10,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a49a268a41852082902),(1,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step105339 : Forces 14 118 13 [1,3,0,11,0,0,6,10,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step105340 : Forces 14 118 13 [1,3,12,11,0,0,6,10,8,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step105341 : Forces 14 118 13 [1,3,0,11,12,0,6,10,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105342 : Forces 14 118 13 [1,3,0,11,0,12,6,10,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105343 : Forces 14 118 13 [1,3,0,11,0,0,6,10,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61004 : Forces 14 118 12 [1,3,0,11,0,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105340⟩, True.intro⟩, step105341⟩, step105342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105344 : Forces 14 118 13 [1,3,0,0,11,0,6,10,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step105345 : Forces 14 118 13 [1,3,12,0,11,0,6,10,8,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step105346 : Forces 14 118 13 [1,3,0,12,11,0,6,10,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step105347 : Forces 14 118 13 [1,3,0,0,11,12,6,10,8,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step105348 : Forces 14 118 13 [1,3,0,0,11,0,6,10,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step61005 : Forces 14 118 12 [1,3,0,0,11,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step105344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105345⟩, step105346⟩, True.intro⟩, step105347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61006 : Forces 14 118 12 [1,3,0,0,0,11,6,10,8,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step61007 : Forces 14 118 12 [1,3,0,0,0,0,6,10,8,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32447 : Forces 14 118 11 [1,3,0,0,0,0,6,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step61002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61003⟩, step61004⟩, step61005⟩, step61006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32448 : Forces 14 118 11 [1,3,0,0,0,0,6,0,8,9,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17462 : Forces 14 118 10 [1,3,0,0,0,0,6,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step32442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32443⟩, step32444⟩, step32445⟩, step32446⟩, True.intro⟩, step32447⟩, True.intro⟩, True.intro⟩, step32448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32449 : Forces 14 118 11 [1,3,0,0,0,0,6,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step32450 : Forces 14 118 11 [1,3,10,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step61008 : Forces 14 118 12 [1,3,0,10,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step61009 : Forces 14 118 12 [1,3,11,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step105349 : Forces 14 118 13 [1,3,0,10,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105350 : Forces 14 118 13 [1,3,12,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145167 : Forces 14 118 14 [1,3,0,10,11,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145168 : Forces 14 118 14 [1,3,13,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145169 : Forces 14 118 14 [1,3,0,10,11,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step145170 : Forces 14 118 14 [1,3,0,10,11,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step105351 : Forces 14 118 13 [1,3,0,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145169⟩, True.intro⟩, step145170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145171 : Forces 14 118 14 [1,3,0,10,11,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145172 : Forces 14 118 14 [1,3,13,10,11,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176616 : Forces 14 118 16 [1,3,0,10,11,13,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176617 : Forces 14 118 16 [1,3,15,10,11,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step176618 : Forces 14 118 16 [1,3,0,10,11,13,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step166339 : Forces 14 118 15 [1,3,0,10,11,13,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145173 : Forces 14 118 14 [1,3,0,10,11,13,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166339
  decide +kernel

theorem step145174 : Forces 14 118 14 [1,3,0,10,11,0,6,12,8,13,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step105352 : Forces 14 118 13 [1,3,0,10,11,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145172⟩, True.intro⟩, True.intro⟩, step145173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105353 : Forces 14 118 13 [1,3,0,10,11,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step61010 : Forces 14 118 12 [1,3,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step105349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105350⟩, True.intro⟩, True.intro⟩, step105351⟩, True.intro⟩, step105352⟩, True.intro⟩, step105353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105354 : Forces 14 118 13 [1,3,0,10,0,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step105355 : Forces 14 118 13 [1,3,12,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145175 : Forces 14 118 14 [1,3,0,10,12,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145176 : Forces 14 118 14 [1,3,13,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176619 : Forces 14 118 16 [1,3,0,10,12,11,6,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176620 : Forces 14 118 16 [1,3,15,10,12,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step176621 : Forces 14 118 16 [1,3,0,10,12,11,6,13,8,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step166340 : Forces 14 118 15 [1,3,0,10,12,11,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145177 : Forces 14 118 14 [1,3,0,10,12,11,6,13,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166340
  decide +kernel

theorem step145178 : Forces 14 118 14 [1,3,0,10,12,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step105356 : Forces 14 118 13 [1,3,0,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145177⟩, True.intro⟩, step145178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145179 : Forces 14 118 14 [1,3,0,10,0,11,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step145180 : Forces 14 118 14 [1,3,13,10,0,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176622 : Forces 14 118 16 [1,3,0,10,13,11,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176623 : Forces 14 118 16 [1,3,15,10,13,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step176624 : Forces 14 118 16 [1,3,0,10,13,11,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step166341 : Forces 14 118 15 [1,3,0,10,13,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145181 : Forces 14 118 14 [1,3,0,10,13,11,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166341
  decide +kernel

theorem step145182 : Forces 14 118 14 [1,3,0,10,0,11,6,12,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step105357 : Forces 14 118 13 [1,3,0,10,0,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145180⟩, True.intro⟩, step145181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105358 : Forces 14 118 13 [1,3,0,10,0,11,6,0,8,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step61011 : Forces 14 118 12 [1,3,0,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step105354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105355⟩, True.intro⟩, step105356⟩, True.intro⟩, True.intro⟩, step105357⟩, True.intro⟩, step105358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105359 : Forces 14 118 13 [1,3,0,10,0,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step105360 : Forces 14 118 13 [1,3,12,10,0,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145183 : Forces 14 118 14 [1,3,0,10,12,0,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145184 : Forces 14 118 14 [1,3,13,10,12,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145185 : Forces 14 118 14 [1,3,0,10,12,13,6,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step145186 : Forces 14 118 14 [1,3,0,10,12,0,6,11,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step105361 : Forces 14 118 13 [1,3,0,10,12,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145184⟩, True.intro⟩, True.intro⟩, step145185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145187 : Forces 14 118 14 [1,3,0,10,0,12,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step145188 : Forces 14 118 14 [1,3,13,10,0,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145189 : Forces 14 118 14 [1,3,0,10,13,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step145190 : Forces 14 118 14 [1,3,0,10,0,12,6,11,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step105362 : Forces 14 118 13 [1,3,0,10,0,12,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145188⟩, True.intro⟩, step145189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105363 : Forces 14 118 13 [1,3,0,10,0,0,6,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step61012 : Forces 14 118 12 [1,3,0,10,0,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step105359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105360⟩, True.intro⟩, step105361⟩, step105362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61013 : Forces 14 118 12 [1,3,0,10,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 9999 [(566,p 0x54a41c9a239482c518828c2),(189,p 0x54a41c99e39482c418820c2),(283,p 0x4c941c89e294824418820c2),(94,p 0x4c941c89e294824318818c2),(377,p 0x4c941c79e294824318818c2)] ?_
  decide +kernel

theorem step32451 : Forces 14 118 11 [1,3,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step61008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61009⟩, True.intro⟩, step61010⟩, step61011⟩, True.intro⟩, step61012⟩, True.intro⟩, step61013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61014 : Forces 14 118 12 [1,3,0,0,10,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step61015 : Forces 14 118 12 [1,3,11,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step105364 : Forces 14 118 13 [1,3,0,11,10,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105365 : Forces 14 118 13 [1,3,12,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145191 : Forces 14 118 14 [1,3,0,11,10,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145192 : Forces 14 118 14 [1,3,13,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145193 : Forces 14 118 14 [1,3,0,11,10,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step145194 : Forces 14 118 14 [1,3,0,11,10,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step105366 : Forces 14 118 13 [1,3,0,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145193⟩, True.intro⟩, step145194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145195 : Forces 14 118 14 [1,3,0,11,10,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145196 : Forces 14 118 14 [1,3,13,11,10,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176625 : Forces 14 118 16 [1,3,0,11,10,13,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176626 : Forces 14 118 16 [1,3,15,11,10,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step176627 : Forces 14 118 16 [1,3,0,11,10,13,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step166342 : Forces 14 118 15 [1,3,0,11,10,13,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145197 : Forces 14 118 14 [1,3,0,11,10,13,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166342
  decide +kernel

theorem step145198 : Forces 14 118 14 [1,3,0,11,10,0,6,12,8,13,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step105367 : Forces 14 118 13 [1,3,0,11,10,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145196⟩, True.intro⟩, True.intro⟩, step145197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105368 : Forces 14 118 13 [1,3,0,11,10,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step61016 : Forces 14 118 12 [1,3,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step105364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105365⟩, True.intro⟩, True.intro⟩, step105366⟩, True.intro⟩, step105367⟩, True.intro⟩, step105368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105369 : Forces 14 118 13 [1,3,0,0,10,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step105370 : Forces 14 118 13 [1,3,12,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145199 : Forces 14 118 14 [1,3,0,12,10,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step145200 : Forces 14 118 14 [1,3,13,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145201 : Forces 14 118 14 [1,3,0,12,10,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step145202 : Forces 14 118 14 [1,3,0,12,10,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step105371 : Forces 14 118 13 [1,3,0,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145201⟩, True.intro⟩, step145202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145203 : Forces 14 118 14 [1,3,0,0,10,11,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step145204 : Forces 14 118 14 [1,3,13,0,10,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176628 : Forces 14 118 16 [1,3,0,13,10,11,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176629 : Forces 14 118 16 [1,3,15,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step176630 : Forces 14 118 16 [1,3,0,13,10,11,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step166343 : Forces 14 118 15 [1,3,0,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145205 : Forces 14 118 14 [1,3,0,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166343
  decide +kernel

theorem step145206 : Forces 14 118 14 [1,3,0,0,10,11,6,12,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step105372 : Forces 14 118 13 [1,3,0,0,10,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145204⟩, step145205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105373 : Forces 14 118 13 [1,3,0,0,10,11,6,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step61017 : Forces 14 118 12 [1,3,0,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step105369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105370⟩, step105371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105372⟩, True.intro⟩, step105373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105374 : Forces 14 118 13 [1,3,0,0,10,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step105375 : Forces 14 118 13 [1,3,12,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step145207 : Forces 14 118 14 [1,3,0,12,10,0,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145208 : Forces 14 118 14 [1,3,13,12,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step145209 : Forces 14 118 14 [1,3,0,12,10,13,6,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step145210 : Forces 14 118 14 [1,3,0,12,10,0,6,11,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step105376 : Forces 14 118 13 [1,3,0,12,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145208⟩, True.intro⟩, True.intro⟩, step145209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145211 : Forces 14 118 14 [1,3,0,0,10,12,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step145212 : Forces 14 118 14 [1,3,13,0,10,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176631 : Forces 14 118 16 [1,3,0,13,10,12,6,11,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176632 : Forces 14 118 16 [1,3,15,13,10,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step176633 : Forces 14 118 16 [1,3,0,13,10,12,6,11,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step166344 : Forces 14 118 15 [1,3,0,13,10,12,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step176631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145213 : Forces 14 118 14 [1,3,0,13,10,12,6,11,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166344
  decide +kernel

theorem step145214 : Forces 14 118 14 [1,3,0,0,10,12,6,11,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step105377 : Forces 14 118 13 [1,3,0,0,10,12,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step145211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145212⟩, step145213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105378 : Forces 14 118 13 [1,3,0,0,10,0,6,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step61018 : Forces 14 118 12 [1,3,0,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step105374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105375⟩, step105376⟩, True.intro⟩, step105377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61019 : Forces 14 118 12 [1,3,0,0,10,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32452 : Forces 14 118 11 [1,3,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step61014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61015⟩, step61016⟩, True.intro⟩, step61017⟩, True.intro⟩, step61018⟩, True.intro⟩, step61019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32453 : Forces 14 118 11 [1,3,0,0,0,10,6,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step32454 : Forces 14 118 11 [1,3,0,0,0,0,6,10,8,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step32455 : Forces 14 118 11 [1,3,0,0,0,0,6,0,8,10,9,5,2] [] Required := by
  refine priced 10001 [(376,p 0xb94839344f2c518828c2),(422,p 0xa94839344f2c518828c2),(94,p 0x99283913cd24418820c2),(235,p 0x99283913cb24418820c2),(141,p 0x99083913c91c318818c2),(47,p 0x990838f3491c318818c2),(93,p 0x10840f2c91c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step17463 : Forces 14 118 10 [1,3,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step32449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32450⟩, step32451⟩, step32452⟩, step32453⟩, True.intro⟩, step32454⟩, True.intro⟩, step32455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17464 : Forces 14 118 10 [1,3,0,0,0,0,6,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
