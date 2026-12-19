import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31553 : Forces 14 118 11 [1,3,0,6,0,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31554 : Forces 14 118 11 [1,3,10,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6db2d492a520e44f18a40a51852882942),(1,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step57960 : Forces 14 118 12 [1,3,0,6,10,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57961 : Forces 14 118 12 [1,3,11,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step99286 : Forces 14 118 13 [1,3,0,6,10,11,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99287 : Forces 14 118 13 [1,3,12,6,10,11,8,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step99288 : Forces 14 118 13 [1,3,0,6,10,11,8,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step99289 : Forces 14 118 13 [1,3,0,6,10,11,8,0,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99290 : Forces 14 118 13 [1,3,0,6,10,11,8,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57962 : Forces 14 118 12 [1,3,0,6,10,11,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99288⟩, True.intro⟩, step99289⟩, step99290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99291 : Forces 14 118 13 [1,3,0,6,10,0,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99292 : Forces 14 118 13 [1,3,12,6,10,0,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step99293 : Forces 14 118 13 [1,3,0,6,10,12,8,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99294 : Forces 14 118 13 [1,3,0,6,10,0,8,11,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99295 : Forces 14 118 13 [1,3,0,6,10,0,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57963 : Forces 14 118 12 [1,3,0,6,10,0,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99292⟩, True.intro⟩, True.intro⟩, step99293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99294⟩, step99295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57964 : Forces 14 118 12 [1,3,0,6,10,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step57965 : Forces 14 118 12 [1,3,0,6,10,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31555 : Forces 14 118 11 [1,3,0,6,10,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57961⟩, True.intro⟩, True.intro⟩, step57962⟩, True.intro⟩, step57963⟩, True.intro⟩, step57964⟩, step57965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57966 : Forces 14 118 12 [1,3,0,6,0,10,8,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57967 : Forces 14 118 12 [1,3,11,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40c51852882942),(1,p 0x6d72949264a0e21061a2948)] ?_
  decide +kernel

theorem step99296 : Forces 14 118 13 [1,3,0,6,11,10,8,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99297 : Forces 14 118 13 [1,3,12,6,11,10,8,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99298 : Forces 14 118 13 [1,3,0,6,11,10,8,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step99299 : Forces 14 118 13 [1,3,0,6,11,10,8,0,9,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99300 : Forces 14 118 13 [1,3,0,6,11,10,8,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step57968 : Forces 14 118 12 [1,3,0,6,11,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99298⟩, True.intro⟩, step99299⟩, step99300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99301 : Forces 14 118 13 [1,3,0,6,0,10,8,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99302 : Forces 14 118 13 [1,3,12,6,0,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99303 : Forces 14 118 13 [1,3,0,6,12,10,8,11,9,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step140212 : Forces 14 118 14 [1,3,0,6,0,10,8,11,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140213 : Forces 14 118 14 [1,3,13,6,0,10,8,11,9,12,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140214 : Forces 14 118 14 [1,3,0,6,13,10,8,11,9,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step140215 : Forces 14 118 14 [1,3,0,6,0,10,8,11,9,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step99304 : Forces 14 118 13 [1,3,0,6,0,10,8,11,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step140212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140213⟩, True.intro⟩, step140214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99305 : Forces 14 118 13 [1,3,0,6,0,10,8,11,9,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57969 : Forces 14 118 12 [1,3,0,6,0,10,8,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99302⟩, True.intro⟩, step99303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99304⟩, step99305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99306 : Forces 14 118 13 [1,3,0,6,0,10,8,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99307 : Forces 14 118 13 [1,3,12,6,0,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99308 : Forces 14 118 13 [1,3,0,6,12,10,8,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step99309 : Forces 14 118 13 [1,3,0,6,0,10,8,12,9,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step99310 : Forces 14 118 13 [1,3,0,6,0,10,8,0,9,11,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step57970 : Forces 14 118 12 [1,3,0,6,0,10,8,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step99306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99307⟩, True.intro⟩, step99308⟩, True.intro⟩, True.intro⟩, step99309⟩, True.intro⟩, True.intro⟩, step99310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57971 : Forces 14 118 12 [1,3,0,6,0,10,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31556 : Forces 14 118 11 [1,3,0,6,0,10,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57967⟩, True.intro⟩, step57968⟩, True.intro⟩, True.intro⟩, step57969⟩, True.intro⟩, step57970⟩, step57971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57972 : Forces 14 118 12 [1,3,0,6,0,0,8,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step57973 : Forces 14 118 12 [1,3,11,6,0,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a48a5208962948)] ?_
  decide +kernel

theorem step99311 : Forces 14 118 13 [1,3,0,6,11,0,8,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99312 : Forces 14 118 13 [1,3,12,6,11,0,8,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step140216 : Forces 14 118 14 [1,3,0,6,11,12,8,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step140217 : Forces 14 118 14 [1,3,13,6,11,12,8,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step140218 : Forces 14 118 14 [1,3,0,6,11,12,8,10,9,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step140219 : Forces 14 118 14 [1,3,0,6,11,12,8,10,9,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99313 : Forces 14 118 13 [1,3,0,6,11,12,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step140216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140218⟩, step140219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99314 : Forces 14 118 13 [1,3,0,6,11,0,8,10,9,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99315 : Forces 14 118 13 [1,3,0,6,11,0,8,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step57974 : Forces 14 118 12 [1,3,0,6,11,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step99311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99312⟩, True.intro⟩, True.intro⟩, step99313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99314⟩, step99315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57975 : Forces 14 118 12 [1,3,0,6,0,11,8,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step99316 : Forces 14 118 13 [1,3,0,6,0,0,8,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99317 : Forces 14 118 13 [1,3,12,6,0,0,8,10,9,11,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99318 : Forces 14 118 13 [1,3,0,6,12,0,8,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step99319 : Forces 14 118 13 [1,3,0,6,0,12,8,10,9,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step99320 : Forces 14 118 13 [1,3,0,6,0,0,8,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step57976 : Forces 14 118 12 [1,3,0,6,0,0,8,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step99316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99317⟩, True.intro⟩, step99318⟩, step99319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57977 : Forces 14 118 12 [1,3,0,6,0,0,8,10,9,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31557 : Forces 14 118 11 [1,3,0,6,0,0,8,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step57972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57973⟩, True.intro⟩, step57974⟩, step57975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step57976⟩, step57977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57978 : Forces 14 118 12 [1,3,0,6,0,0,8,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57979 : Forces 14 118 12 [1,3,11,6,0,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad42d692a520e44f18a40a51852882942),(1,p 0x6ad64c841c7962948)] ?_
  decide +kernel

theorem step57980 : Forces 14 118 12 [1,3,0,6,11,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step57981 : Forces 14 118 12 [1,3,0,6,0,11,8,0,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step57982 : Forces 14 118 12 [1,3,0,6,0,0,8,11,9,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step57983 : Forces 14 118 12 [1,3,0,6,0,0,8,0,9,10,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step31558 : Forces 14 118 11 [1,3,0,6,0,0,8,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step57978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57979⟩, True.intro⟩, step57980⟩, step57981⟩, True.intro⟩, step57982⟩, True.intro⟩, True.intro⟩, step57983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57984 : Forces 14 118 12 [1,3,0,6,0,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57985 : Forces 14 118 12 [1,3,11,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step57986 : Forces 14 118 12 [1,3,0,6,11,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step99321 : Forces 14 118 13 [1,3,0,6,0,11,8,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99322 : Forces 14 118 13 [1,3,12,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140220 : Forces 14 118 14 [1,3,0,6,12,11,8,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140221 : Forces 14 118 14 [1,3,13,6,12,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step165210 : Forces 14 118 15 [1,3,0,6,12,11,8,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165211 : Forces 14 118 15 [1,3,14,6,12,11,8,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165212 : Forces 14 118 15 [1,3,0,6,12,11,8,13,9,14,10,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step140222 : Forces 14 118 14 [1,3,0,6,12,11,8,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step165210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140223 : Forces 14 118 14 [1,3,0,6,12,11,8,0,9,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step99323 : Forces 14 118 13 [1,3,0,6,12,11,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step140220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140222⟩, True.intro⟩, step140223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140224 : Forces 14 118 14 [1,3,0,6,0,11,8,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140225 : Forces 14 118 14 [1,3,13,6,0,11,8,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140226 : Forces 14 118 14 [1,3,0,6,13,11,8,12,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step140227 : Forces 14 118 14 [1,3,0,6,0,11,8,12,9,13,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step99324 : Forces 14 118 13 [1,3,0,6,0,11,8,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step140224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140225⟩, True.intro⟩, step140226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99325 : Forces 14 118 13 [1,3,0,6,0,11,8,0,9,12,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step57987 : Forces 14 118 12 [1,3,0,6,0,11,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step99321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99322⟩, True.intro⟩, step99323⟩, True.intro⟩, True.intro⟩, step99324⟩, True.intro⟩, step99325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99326 : Forces 14 118 13 [1,3,0,6,0,0,8,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99327 : Forces 14 118 13 [1,3,12,6,0,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140228 : Forces 14 118 14 [1,3,0,6,12,0,8,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140229 : Forces 14 118 14 [1,3,13,6,12,0,8,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step165213 : Forces 14 118 15 [1,3,0,6,12,13,8,11,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165214 : Forces 14 118 15 [1,3,14,6,12,13,8,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165215 : Forces 14 118 15 [1,3,0,6,12,13,8,11,9,14,10,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step140230 : Forces 14 118 14 [1,3,0,6,12,13,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step165213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140231 : Forces 14 118 14 [1,3,0,6,12,0,8,11,9,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step99328 : Forces 14 118 13 [1,3,0,6,12,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step140228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140229⟩, True.intro⟩, True.intro⟩, step140230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99329 : Forces 14 118 13 [1,3,0,6,0,12,8,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99330 : Forces 14 118 13 [1,3,0,6,0,0,8,11,9,12,10,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step57988 : Forces 14 118 12 [1,3,0,6,0,0,8,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step99326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99327⟩, True.intro⟩, step99328⟩, step99329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57989 : Forces 14 118 12 [1,3,0,6,0,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step31559 : Forces 14 118 11 [1,3,0,6,0,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step57984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57985⟩, True.intro⟩, step57986⟩, step57987⟩, True.intro⟩, step57988⟩, True.intro⟩, step57989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17277 : Forces 14 118 10 [1,3,0,6,0,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step31553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31554⟩, True.intro⟩, step31555⟩, step31556⟩, True.intro⟩, step31557⟩, True.intro⟩, step31558⟩, step31559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31560 : Forces 14 118 11 [1,3,0,6,0,0,8,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31561 : Forces 14 118 11 [1,3,10,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step57990 : Forces 14 118 12 [1,3,0,6,10,0,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step57991 : Forces 14 118 12 [1,3,11,6,10,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step99331 : Forces 14 118 13 [1,3,0,6,10,11,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99332 : Forces 14 118 13 [1,3,12,6,10,11,8,0,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step140232 : Forces 14 118 14 [1,3,0,6,10,11,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140233 : Forces 14 118 14 [1,3,13,6,10,11,8,12,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step140234 : Forces 14 118 14 [1,3,0,6,10,11,8,12,13,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step140235 : Forces 14 118 14 [1,3,0,6,10,11,8,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99333 : Forces 14 118 13 [1,3,0,6,10,11,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140234⟩, True.intro⟩, step140235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99334 : Forces 14 118 13 [1,3,0,6,10,11,8,0,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99335 : Forces 14 118 13 [1,3,0,6,10,11,8,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step57992 : Forces 14 118 12 [1,3,0,6,10,11,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99333⟩, step99334⟩, True.intro⟩, step99335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99336 : Forces 14 118 13 [1,3,0,6,10,0,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99337 : Forces 14 118 13 [1,3,12,6,10,0,8,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140236 : Forces 14 118 14 [1,3,0,6,10,12,8,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140237 : Forces 14 118 14 [1,3,13,6,10,12,8,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140238 : Forces 14 118 14 [1,3,0,6,10,12,8,11,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step140239 : Forces 14 118 14 [1,3,0,6,10,12,8,11,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99338 : Forces 14 118 13 [1,3,0,6,10,12,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140238⟩, True.intro⟩, step140239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99339 : Forces 14 118 13 [1,3,0,6,10,0,8,11,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99340 : Forces 14 118 13 [1,3,0,6,10,0,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57993 : Forces 14 118 12 [1,3,0,6,10,0,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99337⟩, True.intro⟩, True.intro⟩, step99338⟩, True.intro⟩, True.intro⟩, step99339⟩, True.intro⟩, step99340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57994 : Forces 14 118 12 [1,3,0,6,10,0,8,0,11,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step57995 : Forces 14 118 12 [1,3,0,6,10,0,8,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31562 : Forces 14 118 11 [1,3,0,6,10,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step57990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57991⟩, True.intro⟩, True.intro⟩, step57992⟩, True.intro⟩, step57993⟩, step57994⟩, True.intro⟩, step57995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57996 : Forces 14 118 12 [1,3,0,6,0,10,8,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57997 : Forces 14 118 12 [1,3,11,6,0,10,8,0,0,9,0,5,2] [] Required := by
  refine priced 9 [(2,p 0x365ad455321071a2948),(1,p 0x5ad655121071a2948)] ?_
  decide +kernel

theorem step99341 : Forces 14 118 13 [1,3,0,6,11,10,8,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99342 : Forces 14 118 13 [1,3,12,6,11,10,8,0,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step140240 : Forces 14 118 14 [1,3,0,6,11,10,8,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140241 : Forces 14 118 14 [1,3,13,6,11,10,8,12,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step140242 : Forces 14 118 14 [1,3,0,6,11,10,8,12,13,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step140243 : Forces 14 118 14 [1,3,0,6,11,10,8,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99343 : Forces 14 118 13 [1,3,0,6,11,10,8,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140242⟩, True.intro⟩, step140243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99344 : Forces 14 118 13 [1,3,0,6,11,10,8,0,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step99345 : Forces 14 118 13 [1,3,0,6,11,10,8,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step57998 : Forces 14 118 12 [1,3,0,6,11,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99343⟩, step99344⟩, True.intro⟩, step99345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99346 : Forces 14 118 13 [1,3,0,6,0,10,8,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99347 : Forces 14 118 13 [1,3,12,6,0,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99348 : Forces 14 118 13 [1,3,0,6,12,10,8,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step140244 : Forces 14 118 14 [1,3,0,6,0,10,8,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140245 : Forces 14 118 14 [1,3,13,6,0,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step140246 : Forces 14 118 14 [1,3,0,6,13,10,8,11,12,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step140247 : Forces 14 118 14 [1,3,0,6,0,10,8,11,12,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step99349 : Forces 14 118 13 [1,3,0,6,0,10,8,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step140244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140245⟩, True.intro⟩, step140246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99350 : Forces 14 118 13 [1,3,0,6,0,10,8,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step57999 : Forces 14 118 12 [1,3,0,6,0,10,8,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99347⟩, True.intro⟩, step99348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99349⟩, True.intro⟩, step99350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99351 : Forces 14 118 13 [1,3,0,6,0,10,8,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99352 : Forces 14 118 13 [1,3,12,6,0,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step99353 : Forces 14 118 13 [1,3,0,6,12,10,8,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step99354 : Forces 14 118 13 [1,3,0,6,0,10,8,12,11,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step99355 : Forces 14 118 13 [1,3,0,6,0,10,8,0,11,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58000 : Forces 14 118 12 [1,3,0,6,0,10,8,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step99351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99352⟩, True.intro⟩, step99353⟩, True.intro⟩, True.intro⟩, step99354⟩, True.intro⟩, True.intro⟩, step99355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58001 : Forces 14 118 12 [1,3,0,6,0,10,8,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31563 : Forces 14 118 11 [1,3,0,6,0,10,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step57996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57997⟩, True.intro⟩, step57998⟩, True.intro⟩, True.intro⟩, step57999⟩, step58000⟩, True.intro⟩, step58001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58002 : Forces 14 118 12 [1,3,0,6,0,0,8,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step58003 : Forces 14 118 12 [1,3,11,6,0,0,8,10,0,9,0,5,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step99356 : Forces 14 118 13 [1,3,0,6,11,0,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step99357 : Forces 14 118 13 [1,3,12,6,11,0,8,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step140248 : Forces 14 118 14 [1,3,0,6,11,12,8,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140249 : Forces 14 118 14 [1,3,13,6,11,12,8,10,0,9,0,5,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step140250 : Forces 14 118 14 [1,3,0,6,11,12,8,10,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step140251 : Forces 14 118 14 [1,3,0,6,11,12,8,10,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99358 : Forces 14 118 13 [1,3,0,6,11,12,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step140248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140250⟩, True.intro⟩, step140251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99359 : Forces 14 118 13 [1,3,0,6,11,0,8,10,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99360 : Forces 14 118 13 [1,3,0,6,11,0,8,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58004 : Forces 14 118 12 [1,3,0,6,11,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99357⟩, True.intro⟩, True.intro⟩, step99358⟩, True.intro⟩, True.intro⟩, step99359⟩, True.intro⟩, step99360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99361 : Forces 14 118 13 [1,3,0,6,0,11,8,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99362 : Forces 14 118 13 [1,3,12,6,0,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step99363 : Forces 14 118 13 [1,3,0,6,12,11,8,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step140252 : Forces 14 118 14 [1,3,0,6,0,11,8,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140253 : Forces 14 118 14 [1,3,13,6,0,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step140254 : Forces 14 118 14 [1,3,0,6,13,11,8,10,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140255 : Forces 14 118 14 [1,3,0,6,0,11,8,10,12,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step99364 : Forces 14 118 13 [1,3,0,6,0,11,8,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step140252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140253⟩, True.intro⟩, step140254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99365 : Forces 14 118 13 [1,3,0,6,0,11,8,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58005 : Forces 14 118 12 [1,3,0,6,0,11,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step99361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99362⟩, True.intro⟩, step99363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99364⟩, True.intro⟩, step99365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99366 : Forces 14 118 13 [1,3,0,6,0,0,8,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99367 : Forces 14 118 13 [1,3,12,6,0,0,8,10,11,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step99368 : Forces 14 118 13 [1,3,0,6,12,0,8,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step99369 : Forces 14 118 13 [1,3,0,6,0,12,8,10,11,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step99370 : Forces 14 118 13 [1,3,0,6,0,0,8,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58006 : Forces 14 118 12 [1,3,0,6,0,0,8,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step99366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99367⟩, True.intro⟩, step99368⟩, step99369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58007 : Forces 14 118 12 [1,3,0,6,0,0,8,10,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31564 : Forces 14 118 11 [1,3,0,6,0,0,8,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step58002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58003⟩, True.intro⟩, step58004⟩, step58005⟩, True.intro⟩, True.intro⟩, step58006⟩, True.intro⟩, step58007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58008 : Forces 14 118 12 [1,3,0,6,0,0,8,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58009 : Forces 14 118 12 [1,3,11,6,0,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad42d692a520e44f18a40a51852882942),(1,p 0x6ad64c841c7962948)] ?_
  decide +kernel

theorem step58010 : Forces 14 118 12 [1,3,0,6,11,0,8,0,10,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step58011 : Forces 14 118 12 [1,3,0,6,0,11,8,0,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step58012 : Forces 14 118 12 [1,3,0,6,0,0,8,11,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58013 : Forces 14 118 12 [1,3,0,6,0,0,8,0,10,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step31565 : Forces 14 118 11 [1,3,0,6,0,0,8,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step58008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58009⟩, True.intro⟩, step58010⟩, step58011⟩, True.intro⟩, step58012⟩, True.intro⟩, True.intro⟩, step58013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58014 : Forces 14 118 12 [1,3,0,6,0,0,8,0,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58015 : Forces 14 118 12 [1,3,11,6,0,0,8,0,0,9,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step58016 : Forces 14 118 12 [1,3,0,6,11,0,8,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step58017 : Forces 14 118 12 [1,3,0,6,0,11,8,0,0,9,10,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step58018 : Forces 14 118 12 [1,3,0,6,0,0,8,11,0,9,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step58019 : Forces 14 118 12 [1,3,0,6,0,0,8,0,11,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step31566 : Forces 14 118 11 [1,3,0,6,0,0,8,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step58014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58015⟩, True.intro⟩, step58016⟩, step58017⟩, True.intro⟩, step58018⟩, step58019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17278 : Forces 14 118 10 [1,3,0,6,0,0,8,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step31560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31561⟩, True.intro⟩, step31562⟩, step31563⟩, True.intro⟩, step31564⟩, step31565⟩, True.intro⟩, step31566⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
