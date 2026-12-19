import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18574 : Forces 14 118 10 [1,4,7,0,0,0,3,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a278c41852082902),(2,p 0x1b6d554941c89e68841842082102),(2,p 0x1b5534c841c79a2108)] ?_
  decide +kernel

theorem step18575 : Forces 14 118 10 [1,4,7,9,0,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step18576 : Forces 14 118 10 [1,4,7,0,9,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(833,p 0xdb6aa64a0e44731458a41842082102),(834,p 0xdaeaa64a0e3c731458841842082102),(833,p 0x2eaa689083873182108),(833,p 0x5d54c8420318c),(1667,p 0x2a4a52)] ?_
  decide +kernel

theorem step18577 : Forces 14 118 10 [1,4,7,0,0,9,3,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step18578 : Forces 14 118 10 [1,4,7,0,0,0,3,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step34988 : Forces 14 118 11 [1,4,7,0,0,0,3,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step34989 : Forces 14 118 11 [1,4,7,10,0,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step34990 : Forces 14 118 11 [1,4,7,0,10,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6d72949264a0e3c731458841842082102),(1,p 0xb94a508420318c),(1,p 0x5294)] ?_
  decide +kernel

theorem step34991 : Forces 14 118 11 [1,4,7,0,0,10,3,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x6d52949264a0e21061e58841842082102),(1428,p 0x32529444841c5922106),(2857,p 0x5ca528294a)] ?_
  decide +kernel

theorem step34992 : Forces 14 118 11 [1,4,7,0,0,0,3,10,9,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1b5ca52479a58841842082102),(666,p 0x1b5ca52479658841842082102),(667,p 0x1b54a5247962108),(2000,p 0x1754a5247962108),(667,p 0x5ca5287962108)] ?_
  decide +kernel

theorem step34993 : Forces 14 118 11 [1,4,7,0,0,0,3,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad254a41c99e68a41852082902),(1,p 0x5ad644841c7962108),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step34994 : Forces 14 118 11 [1,4,7,0,0,0,3,0,9,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x365a924c941c89e58841842082102),(1,p 0x2e52924c941c79e58841842082102),(1,p 0x2a529244841c7962108)] ?_
  decide +kernel

theorem step18579 : Forces 14 118 10 [1,4,7,0,0,0,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step34988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34989⟩, step34990⟩, step34991⟩, True.intro⟩, step34992⟩, True.intro⟩, step34993⟩, step34994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18580 : Forces 14 118 10 [1,4,7,0,0,0,3,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab51954a41c89e58a41852082902),(555,p 0xd9ab5154c941c89e58a41842082102),(1111,p 0x16b59344841c7962108),(1111,p 0x5ad64c84207962108),(1111,p 0x94a4294a)] ?_
  decide +kernel

theorem step18581 : Forces 14 118 10 [1,4,7,0,0,0,3,0,0,0,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6d74c941c89e58a41842082102),(1428,p 0x55344841c7962108)] ?_
  decide +kernel

theorem step9456 : Forces 14 118 9 [1,4,7,0,0,0,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18575⟩, step18576⟩, step18577⟩, True.intro⟩, step18578⟩, step18579⟩, step18580⟩, step18581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3964 : Forces 14 118 8 [1,4,7,0,0,0,3,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9456
  decide +kernel

theorem step18582 : Forces 14 118 10 [1,4,0,7,0,0,3,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step18583 : Forces 14 118 10 [1,4,9,7,0,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step18584 : Forces 14 118 10 [1,4,0,7,9,0,3,0,0,0,0,6,2] [] Required := by
  refine priced 99 [(4,p 0xdb6daa520e4c831441882c518828c2),(1,p 0xdb6daa520e4c831439882c518828c2),(4,p 0xdb6caa520e4c831439882c518828c2),(1,p 0xdb6baa520e44731439882c518828c2),(1,p 0xdb6aa64a0e44731439882c518828c2),(2,p 0x2d6b264210)] ?_
  decide +kernel

theorem step18585 : Forces 14 118 10 [1,4,0,7,0,9,3,0,0,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step34995 : Forces 14 118 11 [1,4,0,7,0,0,3,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step34996 : Forces 14 118 11 [1,4,10,7,0,0,3,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step34997 : Forces 14 118 11 [1,4,0,7,10,0,3,9,0,0,0,6,2] [] Required := by
  refine priced 9997 [(357,p 0x6db6cb4a05a4e4c831441882c518828c2),(714,p 0x6db5ca4a0524e4c831439882c518828c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step34998 : Forces 14 118 11 [1,4,0,7,0,10,3,9,0,0,0,6,2] [] Required := by
  refine priced 33 [(3,p 0x6db5ca4a0524e25262239482c418820c2),(1,p 0x36daa525025271e314824418820c2),(1,p 0x36baa4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step66593 : Forces 14 118 12 [1,4,0,7,0,0,3,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step66594 : Forces 14 118 12 [1,4,11,7,0,0,3,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step66595 : Forces 14 118 12 [1,4,0,7,11,0,3,9,10,0,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x36d9aa48b5205a8e4c831439882c518828c2),(833,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step66596 : Forces 14 118 12 [1,4,0,7,0,11,3,9,10,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb65a9229482239482c418820c2),(1,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step66597 : Forces 14 118 12 [1,4,0,7,0,0,3,9,10,11,0,6,2] [] Required := by
  refine priced 10001 [(248,p 0x366ad4356916b40b59c9a239482c518828c2),(346,p 0xd9ab50b5a49a239482c518828c2),(50,p 0xd9ab50b5a499e39482c518828c2),(346,p 0xd9ab50b5a499e39482c418820c2),(297,p 0xd9ab50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step66598 : Forces 14 118 12 [1,4,0,7,0,0,3,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step34999 : Forces 14 118 11 [1,4,0,7,0,0,3,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step66593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66594⟩, True.intro⟩, step66595⟩, step66596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66597⟩, step66598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66599 : Forces 14 118 12 [1,4,0,7,0,0,3,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step66600 : Forces 14 118 12 [1,4,11,7,0,0,3,9,0,10,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4d11ca40a51852882942),(715,p 0x6cc5a8a92940949c89e2948)] ?_
  decide +kernel

theorem step66601 : Forces 14 118 12 [1,4,0,7,11,0,3,9,0,10,0,6,2] [] Required := by
  refine priced 10001 [(654,p 0x366ad46cb4a0524e4c831441882c518828c2),(65,p 0x366ad45ca4a0524e44831439882c518828c2),(327,p 0x366ad454a4a0524e44831439882c518828c2),(65,p 0x1b356a2a5250292722398a2c518828c2)] ?_
  decide +kernel

theorem step66602 : Forces 14 118 12 [1,4,0,7,0,11,3,9,0,10,0,6,2] [] Required := by
  refine priced 9998 [(185,p 0x366ad46cb4a0524e292626414834618830c2),(371,p 0x366ad45ca4a0524e252622394824418820c2),(925,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step66603 : Forces 14 118 12 [1,4,0,7,0,0,3,9,11,10,0,6,2] [] Required := by
  refine priced 10001 [(248,p 0x366ad4356916b40b59c9a239482c518828c2),(346,p 0xd9ab50b5a49a239482c518828c2),(50,p 0xd9ab50b5a499e39482c518828c2),(346,p 0xd9ab50b5a499e39482c418820c2),(297,p 0xd9ab50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step66604 : Forces 14 118 12 [1,4,0,7,0,0,3,9,0,10,11,6,2] [] Required := by
  refine priced 10001 [(667,p 0xd96940a49c9a241482c518828c2),(666,p 0xa92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step35000 : Forces 14 118 11 [1,4,0,7,0,0,3,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step66599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66600⟩, True.intro⟩, step66601⟩, step66602⟩, True.intro⟩, True.intro⟩, step66603⟩, True.intro⟩, step66604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66605 : Forces 14 118 12 [1,4,0,7,0,0,3,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step66606 : Forces 14 118 12 [1,4,11,7,0,0,3,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step66607 : Forces 14 118 12 [1,4,0,7,11,0,3,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step66608 : Forces 14 118 12 [1,4,0,7,0,11,3,9,0,0,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step150425 : Forces 14 118 14 [1,4,0,7,0,0,3,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step150426 : Forces 14 118 14 [1,4,13,7,0,0,3,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150427 : Forces 14 118 14 [1,4,0,7,13,0,3,9,11,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step150428 : Forces 14 118 14 [1,4,0,7,0,13,3,9,11,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150429 : Forces 14 118 14 [1,4,0,7,0,0,3,9,11,13,10,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113181 : Forces 14 118 13 [1,4,0,7,0,0,3,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step150425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150426⟩, True.intro⟩, step150427⟩, step150428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66609 : Forces 14 118 12 [1,4,0,7,0,0,3,9,11,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step113181
  decide +kernel

theorem step66610 : Forces 14 118 12 [1,4,0,7,0,0,3,9,0,11,10,6,2] [] Required := by
  refine priced 10001 [(667,p 0xd96940a49c9a241482c518828c2),(666,p 0xa92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step35001 : Forces 14 118 11 [1,4,0,7,0,0,3,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step66605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66606⟩, True.intro⟩, step66607⟩, step66608⟩, True.intro⟩, True.intro⟩, step66609⟩, step66610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18586 : Forces 14 118 10 [1,4,0,7,0,0,3,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step34995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34996⟩, True.intro⟩, step34997⟩, step34998⟩, True.intro⟩, True.intro⟩, step34999⟩, step35000⟩, step35001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35002 : Forces 14 118 11 [1,4,0,7,0,0,3,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step35003 : Forces 14 118 11 [1,4,10,7,0,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step35004 : Forces 14 118 11 [1,4,0,7,10,0,3,0,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6db31492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step66611 : Forces 14 118 12 [1,4,0,7,0,10,3,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step66612 : Forces 14 118 12 [1,4,11,7,0,10,3,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa49529071283111ca40a51852882942),(715,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step66613 : Forces 14 118 12 [1,4,0,7,11,10,3,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x1b6cd524a948389418420a2c518828c2),(357,p 0xdb252924c941c420c24418820c2),(358,p 0xdb252924c941c420c24318818c2)] ?_
  decide +kernel

theorem step66614 : Forces 14 118 12 [1,4,0,7,0,10,3,11,9,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cb524529029472239482c418820c2),(2,p 0xdb65a9229481e394824418820c2),(1,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66615 : Forces 14 118 12 [1,4,0,7,0,10,3,0,9,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step66616 : Forces 14 118 12 [1,4,0,7,0,10,3,0,9,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step35005 : Forces 14 118 11 [1,4,0,7,0,10,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step66611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66612⟩, True.intro⟩, step66613⟩, True.intro⟩, True.intro⟩, step66614⟩, True.intro⟩, step66615⟩, step66616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66617 : Forces 14 118 12 [1,4,0,7,0,0,3,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step66618 : Forces 14 118 12 [1,4,11,7,0,0,3,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step66619 : Forces 14 118 12 [1,4,0,7,11,0,3,10,9,0,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x36d9aa48b5205a8e4c831439882c518828c2),(833,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step66620 : Forces 14 118 12 [1,4,0,7,0,11,3,10,9,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cb524529029472239482c418820c2),(2,p 0xdb65a9229481e394824418820c2),(1,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step66621 : Forces 14 118 12 [1,4,0,7,0,0,3,10,9,11,0,6,2] [] Required := by
  refine priced 10001 [(248,p 0x366ad4356916b40b59c9a239482c518828c2),(346,p 0xd9ab50b5a49a239482c518828c2),(50,p 0xd9ab50b5a499e39482c518828c2),(346,p 0xd9ab50b5a499e39482c418820c2),(297,p 0xd9ab50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step66622 : Forces 14 118 12 [1,4,0,7,0,0,3,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step35006 : Forces 14 118 11 [1,4,0,7,0,0,3,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step66617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66618⟩, True.intro⟩, step66619⟩, step66620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66621⟩, step66622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35007 : Forces 14 118 11 [1,4,0,7,0,0,3,0,9,10,0,6,2] [] Required := by
  refine priced 10002 [(347,p 0x6cd5a86ad254a41caa239482c518828c2),(625,p 0x6cd5a86ad254a41c99e39482c518828c2),(139,p 0x6cd5a85ad254a41c99e314824418820c2),(70,p 0x365ad454941c89a294824418820c2)] ?_
  decide +kernel

theorem step66623 : Forces 14 118 12 [1,4,0,7,0,0,3,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66624 : Forces 14 118 12 [1,4,11,7,0,0,3,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step66625 : Forces 14 118 12 [1,4,0,7,11,0,3,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step113182 : Forces 14 118 13 [1,4,0,7,0,11,3,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113183 : Forces 14 118 13 [1,4,12,7,0,11,3,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step113184 : Forces 14 118 13 [1,4,0,7,12,11,3,0,9,0,10,6,2] [] Required := by
  refine priced 9999 [(417,p 0xd9aa495290712830841442082c518828c2),(416,p 0x6cd524a948389418420a2c518828c2),(417,p 0x3252924c941c420c24418820c2)] ?_
  decide +kernel

theorem step150430 : Forces 14 118 14 [1,4,0,7,0,11,3,12,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150431 : Forces 14 118 14 [1,4,13,7,0,11,3,12,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150432 : Forces 14 118 14 [1,4,0,7,13,11,3,12,9,0,10,6,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step150433 : Forces 14 118 14 [1,4,0,7,0,11,3,12,9,13,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step113185 : Forces 14 118 13 [1,4,0,7,0,11,3,12,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150431⟩, True.intro⟩, step150432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113186 : Forces 14 118 13 [1,4,0,7,0,11,3,0,9,12,10,6,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e250622394824418820c2),(555,p 0x2a4a0e21061e394824418820c2),(556,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step66626 : Forces 14 118 12 [1,4,0,7,0,11,3,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step113182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113183⟩, True.intro⟩, step113184⟩, True.intro⟩, True.intro⟩, step113185⟩, True.intro⟩, step113186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113187 : Forces 14 118 13 [1,4,0,7,0,0,3,11,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113188 : Forces 14 118 13 [1,4,12,7,0,0,3,11,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step150434 : Forces 14 118 14 [1,4,0,7,12,0,3,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150435 : Forces 14 118 14 [1,4,13,7,12,0,3,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150436 : Forces 14 118 14 [1,4,0,7,12,13,3,11,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step150437 : Forces 14 118 14 [1,4,0,7,12,0,3,11,9,13,10,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113189 : Forces 14 118 13 [1,4,0,7,12,0,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150435⟩, True.intro⟩, True.intro⟩, step150436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150438 : Forces 14 118 14 [1,4,0,7,0,12,3,11,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150439 : Forces 14 118 14 [1,4,13,7,0,12,3,11,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150440 : Forces 14 118 14 [1,4,0,7,13,12,3,11,9,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step150441 : Forces 14 118 14 [1,4,0,7,0,12,3,11,9,13,10,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113190 : Forces 14 118 13 [1,4,0,7,0,12,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step150438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150439⟩, True.intro⟩, step150440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113191 : Forces 14 118 13 [1,4,0,7,0,0,3,11,9,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step66627 : Forces 14 118 12 [1,4,0,7,0,0,3,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step113187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113188⟩, True.intro⟩, step113189⟩, step113190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66628 : Forces 14 118 12 [1,4,0,7,0,0,3,0,9,11,10,6,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step35008 : Forces 14 118 11 [1,4,0,7,0,0,3,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step66623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66624⟩, True.intro⟩, step66625⟩, step66626⟩, True.intro⟩, step66627⟩, True.intro⟩, step66628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18587 : Forces 14 118 10 [1,4,0,7,0,0,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step35002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35003⟩, True.intro⟩, step35004⟩, step35005⟩, True.intro⟩, step35006⟩, True.intro⟩, step35007⟩, step35008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18588 : Forces 14 118 10 [1,4,0,7,0,0,3,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step35009 : Forces 14 118 11 [1,4,0,7,0,0,3,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step35010 : Forces 14 118 11 [1,4,10,7,0,0,3,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step35011 : Forces 14 118 11 [1,4,0,7,10,0,3,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step35012 : Forces 14 118 11 [1,4,0,7,0,10,3,0,0,0,9,6,2] [] Required := by
  refine priced 50 [(2,p 0x36baa4a0e25061e39482c418820c2),(3,p 0x36baa4a0e25061e394824418820c2),(2,p 0x36ba64a0e21061e394824418820c2),(1,p 0x2eaa64a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step66629 : Forces 14 118 12 [1,4,0,7,0,0,3,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step66630 : Forces 14 118 12 [1,4,11,7,0,0,3,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113192 : Forces 14 118 13 [1,4,0,7,11,0,3,10,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step113193 : Forces 14 118 13 [1,4,12,7,11,0,3,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113194 : Forces 14 118 13 [1,4,0,7,11,12,3,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step168155 : Forces 14 118 15 [1,4,0,7,11,0,3,10,12,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168156 : Forces 14 118 15 [1,4,14,7,11,0,3,10,12,0,9,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step168157 : Forces 14 118 15 [1,4,0,7,11,14,3,10,12,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step168158 : Forces 14 118 15 [1,4,0,7,11,0,3,10,12,14,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150442 : Forces 14 118 14 [1,4,0,7,11,0,3,10,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step168155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168156⟩, True.intro⟩, True.intro⟩, step168157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113195 : Forces 14 118 13 [1,4,0,7,11,0,3,10,12,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150442
  decide +kernel

theorem step113196 : Forces 14 118 13 [1,4,0,7,11,0,3,10,0,12,9,6,2] [] Required := by
  refine priced 9997 [(435,p 0x6cb4a0524e4c831441882c518828c2),(579,p 0x64a4a0524e44831439882c518828c2),(145,p 0x5494a04a4e447314398824418820c2)] ?_
  decide +kernel

theorem step66631 : Forces 14 118 12 [1,4,0,7,11,0,3,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step113192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113193⟩, True.intro⟩, True.intro⟩, step113194⟩, True.intro⟩, True.intro⟩, step113195⟩, step113196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66632 : Forces 14 118 12 [1,4,0,7,0,11,3,10,0,0,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b5ca4a04a4e252622394824418820c2),(834,p 0x1b5494a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step113197 : Forces 14 118 13 [1,4,0,7,0,0,3,10,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113198 : Forces 14 118 13 [1,4,12,7,0,0,3,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168159 : Forces 14 118 15 [1,4,0,7,12,0,3,10,11,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168160 : Forces 14 118 15 [1,4,14,7,12,0,3,10,11,0,9,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step168161 : Forces 14 118 15 [1,4,0,7,12,14,3,10,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step168162 : Forces 14 118 15 [1,4,0,7,12,0,3,10,11,14,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150443 : Forces 14 118 14 [1,4,0,7,12,0,3,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step168159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168160⟩, True.intro⟩, True.intro⟩, step168161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113199 : Forces 14 118 13 [1,4,0,7,12,0,3,10,11,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150443
  decide +kernel

theorem step113200 : Forces 14 118 13 [1,4,0,7,0,12,3,10,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113201 : Forces 14 118 13 [1,4,0,7,0,0,3,10,11,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step66633 : Forces 14 118 12 [1,4,0,7,0,0,3,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step113197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113198⟩, True.intro⟩, step113199⟩, step113200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66634 : Forces 14 118 12 [1,4,0,7,0,0,3,10,0,11,9,6,2] [] Required := by
  refine priced 10001 [(667,p 0xd96940a49c9a241482c518828c2),(666,p 0xa92940949c89e294824418820c2)] ?_
  decide +kernel

theorem step35013 : Forces 14 118 11 [1,4,0,7,0,0,3,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step66629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66630⟩, True.intro⟩, step66631⟩, step66632⟩, True.intro⟩, True.intro⟩, step66633⟩, step66634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66635 : Forces 14 118 12 [1,4,0,7,0,0,3,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66636 : Forces 14 118 12 [1,4,11,7,0,0,3,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113202 : Forces 14 118 13 [1,4,0,7,11,0,3,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113203 : Forces 14 118 13 [1,4,12,7,11,0,3,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113204 : Forces 14 118 13 [1,4,0,7,11,12,3,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113205 : Forces 14 118 13 [1,4,0,7,11,0,3,12,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113206 : Forces 14 118 13 [1,4,0,7,11,0,3,0,10,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step66637 : Forces 14 118 12 [1,4,0,7,11,0,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step113202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113203⟩, True.intro⟩, True.intro⟩, step113204⟩, True.intro⟩, step113205⟩, True.intro⟩, step113206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66638 : Forces 14 118 12 [1,4,0,7,0,11,3,0,10,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step113207 : Forces 14 118 13 [1,4,0,7,0,0,3,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113208 : Forces 14 118 13 [1,4,12,7,0,0,3,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150444 : Forces 14 118 14 [1,4,0,7,12,0,3,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150445 : Forces 14 118 14 [1,4,13,7,12,0,3,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step186580 : Forces 14 118 19 [1,4,0,7,12,13,3,11,10,0,9,6,2] [18] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186581 : Forces 14 118 19 [1,4,18,7,12,13,3,11,10,0,9,6,2] [] Required := by
  refine collision 2 5 5 9 37 ?_
  decide +kernel

theorem step186582 : Forces 14 118 19 [1,4,0,7,12,13,3,11,10,18,9,6,2] [] Required := by
  refine collision 3 7 9 13 35 ?_
  decide +kernel

theorem step185713 : Forces 14 118 18 [1,4,0,7,12,13,3,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step186580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183281 : Forces 14 118 17 [1,4,0,7,12,13,3,11,10,0,9,6,2] [] Required := by
  refine advance 10 13 ?_ step185713
  decide +kernel

theorem step177675 : Forces 14 118 16 [1,4,0,7,12,13,3,11,10,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step183281
  decide +kernel

theorem step168163 : Forces 14 118 15 [1,4,0,7,12,13,3,11,10,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177675
  decide +kernel

theorem step150446 : Forces 14 118 14 [1,4,0,7,12,13,3,11,10,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step168163
  decide +kernel

theorem step150447 : Forces 14 118 14 [1,4,0,7,12,0,3,11,10,13,9,6,2] [] Required := by
  refine priced 10000 [(798,p 0x4c831439882c518828c2),(94,p 0x447314318824418820c2),(235,p 0x22398a24418820c2),(141,p 0x22398a1c318818c2),(47,p 0x1e318a1c318818c2),(93,p 0x398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step113209 : Forces 14 118 13 [1,4,0,7,12,0,3,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step150444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150445⟩, True.intro⟩, True.intro⟩, step150446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113210 : Forces 14 118 13 [1,4,0,7,0,12,3,11,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113211 : Forces 14 118 13 [1,4,0,7,0,0,3,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step66639 : Forces 14 118 12 [1,4,0,7,0,0,3,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step113207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113208⟩, True.intro⟩, step113209⟩, step113210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66640 : Forces 14 118 12 [1,4,0,7,0,0,3,0,10,11,9,6,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step35014 : Forces 14 118 11 [1,4,0,7,0,0,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step66635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66636⟩, True.intro⟩, step66637⟩, step66638⟩, True.intro⟩, step66639⟩, True.intro⟩, step66640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35015 : Forces 14 118 11 [1,4,0,7,0,0,3,0,0,10,9,6,2] [] Required := by
  refine priced 10002 [(370,p 0x1b5ca41c9a241482c518828c2),(212,p 0x1b54a41c8a239482c518828c2),(265,p 0x1954941c89e394824418820c2),(52,p 0x174c941c89e394824418820c2),(477,p 0x154c941c89e294824418820c2)] ?_
  decide +kernel

theorem step18589 : Forces 14 118 10 [1,4,0,7,0,0,3,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step35009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35010⟩, True.intro⟩, step35011⟩, step35012⟩, True.intro⟩, step35013⟩, step35014⟩, step35015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9457 : Forces 14 118 9 [1,4,0,7,0,0,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18583⟩, True.intro⟩, step18584⟩, step18585⟩, True.intro⟩, step18586⟩, step18587⟩, step18588⟩, step18589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3965 : Forces 14 118 8 [1,4,0,7,0,0,3,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9457
  decide +kernel

theorem step18590 : Forces 14 118 10 [1,4,0,0,7,0,3,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
