import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18918 : Forces 14 118 10 [1,4,0,0,0,0,0,3,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step18919 : Forces 14 118 10 [1,4,9,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 9997 [(377,p 0xdb66a9235482a9a268c41852082902),(1132,p 0xdae529229482689a58841842082102),(189,p 0x1b294a226962108),(189,p 0x17294a226962108),(188,p 0x17294a1e6962108),(1510,p 0x1a294a)] ?_
  decide +kernel

theorem step67842 : Forces 14 118 12 [1,4,0,9,0,0,0,3,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step67843 : Forces 14 118 12 [1,4,11,9,0,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db2d4914a4134cd18a40a51852882942),(1,p 0xdaa529229482679a2948)] ?_
  decide +kernel

theorem step114328 : Forces 14 118 13 [1,4,0,9,11,0,0,3,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step114329 : Forces 14 118 13 [1,4,12,9,11,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0xdb66a9235482a99262873103186),(1053,p 0x36a94a48a52099e318a)] ?_
  decide +kernel

theorem step114330 : Forces 14 118 13 [1,4,0,9,11,12,0,3,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c834618830c2),(1,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step114331 : Forces 14 118 13 [1,4,0,9,11,0,12,3,7,0,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x36d9aa48d5205a8e4c9314418834518828c2),(588,p 0xdaa5292294822318a24418820c2),(589,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step114332 : Forces 14 118 13 [1,4,0,9,11,0,0,3,7,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step114333 : Forces 14 118 13 [1,4,0,9,11,0,0,3,7,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step67844 : Forces 14 118 12 [1,4,0,9,11,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step114328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114329⟩, True.intro⟩, True.intro⟩, step114330⟩, step114331⟩, True.intro⟩, True.intro⟩, step114332⟩, step114333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67845 : Forces 14 118 12 [1,4,0,9,0,11,0,3,7,0,0,6,2] [] Required := by
  refine priced 10005 [(278,p 0x6db35491aa41728e626414834618830c2),(278,p 0x6db35491aa41524e626414834618830c2),(555,p 0x6d7294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step67846 : Forces 14 118 12 [1,4,0,9,0,0,11,3,7,0,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa40b51caa6414834618830c2),(714,p 0x36b94a48a52089a294824418820c2),(715,p 0xb5ac294a)] ?_
  decide +kernel

theorem step67847 : Forces 14 118 12 [1,4,0,9,0,0,0,3,7,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x6cd5a86ad235682aaa2394834518828c2),(555,p 0x6cd5a86ad22d682a9a2394834518828c2),(159,p 0x6cd5a86ad22d682a9a231482c518828c2),(79,p 0x1b2d6a2a89a294824418820c2),(159,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step114334 : Forces 14 118 13 [1,4,0,9,0,0,0,3,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step114335 : Forces 14 118 13 [1,4,12,9,0,0,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step151022 : Forces 14 118 14 [1,4,0,9,12,0,0,3,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step151023 : Forces 14 118 14 [1,4,13,9,12,0,0,3,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168569 : Forces 14 118 15 [1,4,0,9,12,13,0,3,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168570 : Forces 14 118 15 [1,4,14,9,12,13,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168571 : Forces 14 118 15 [1,4,0,9,12,13,14,3,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step168572 : Forces 14 118 15 [1,4,0,9,12,13,0,3,7,14,11,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step151024 : Forces 14 118 14 [1,4,0,9,12,13,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step168569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168571⟩, True.intro⟩, True.intro⟩, step168572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151025 : Forces 14 118 14 [1,4,0,9,12,0,13,3,7,0,11,6,2] [] Required := by
  refine priced 5000 [(263,p 0xd9aa48d520528e4c9314418834518828c2),(395,p 0x2e5292294822318a24418820c2)] ?_
  decide +kernel

theorem step151026 : Forces 14 118 14 [1,4,0,9,12,0,0,3,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step114336 : Forces 14 118 13 [1,4,0,9,12,0,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step151022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151023⟩, True.intro⟩, True.intro⟩, step151024⟩, step151025⟩, True.intro⟩, True.intro⟩, step151026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151027 : Forces 14 118 14 [1,4,0,9,0,12,0,3,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151028 : Forces 14 118 14 [1,4,13,9,0,12,0,3,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168573 : Forces 14 118 15 [1,4,0,9,13,12,0,3,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168574 : Forces 14 118 15 [1,4,14,9,13,12,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168575 : Forces 14 118 15 [1,4,0,9,13,12,14,3,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step168576 : Forces 14 118 15 [1,4,0,9,13,12,0,3,7,14,11,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step151029 : Forces 14 118 14 [1,4,0,9,13,12,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step168573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168575⟩, True.intro⟩, True.intro⟩, step168576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151030 : Forces 14 118 14 [1,4,0,9,0,12,13,3,7,0,11,6,2] [] Required := by
  refine priced 10006 [(455,p 0x6cd5246a902d4726414834518828c2),(909,p 0x2e529229481a294824418820c2),(1363,p 0x294a)] ?_
  decide +kernel

theorem step151031 : Forces 14 118 14 [1,4,0,9,0,12,0,3,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114337 : Forces 14 118 13 [1,4,0,9,0,12,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step151027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151028⟩, True.intro⟩, step151029⟩, True.intro⟩, step151030⟩, True.intro⟩, True.intro⟩, step151031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114338 : Forces 14 118 13 [1,4,0,9,0,0,12,3,7,0,11,6,2] [] Required := by
  refine priced 10006 [(455,p 0x1b35491aa40b51c9a6414834518828c2),(909,p 0xb94a48a52089a294824418820c2)] ?_
  decide +kernel

theorem step114339 : Forces 14 118 13 [1,4,0,9,0,0,0,3,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step67848 : Forces 14 118 12 [1,4,0,9,0,0,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step114334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114335⟩, True.intro⟩, step114336⟩, step114337⟩, step114338⟩, True.intro⟩, True.intro⟩, step114339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35709 : Forces 14 118 11 [1,4,0,9,0,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step67842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67843⟩, True.intro⟩, step67844⟩, step67845⟩, step67846⟩, True.intro⟩, True.intro⟩, step67847⟩, step67848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18920 : Forces 14 118 10 [1,4,0,9,0,0,0,3,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step35709
  decide +kernel

theorem step67849 : Forces 14 118 12 [1,4,0,0,9,0,0,3,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step67850 : Forces 14 118 12 [1,4,11,0,9,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa4154c931478c41862083102),(333,p 0x3652944463182108),(1000,p 0x2e52944463182108)] ?_
  decide +kernel

theorem step67851 : Forces 14 118 12 [1,4,0,11,9,0,0,3,7,0,0,6,2] [] Required := by
  refine priced 10003 [(333,p 0x6db35491aa4154c9314418834618830c2),(334,p 0x6db35491aa4154c9314418834518828c2),(666,p 0x1b54a52499a318a24318818c2)] ?_
  decide +kernel

theorem step67852 : Forces 14 118 12 [1,4,0,0,9,11,0,3,7,0,0,6,2] [] Required := by
  refine priced 10002 [(341,p 0x6db35491aa41728e612729134618830c2),(341,p 0x6db35491aa41524e612728f34618830c2),(113,p 0x6ca528990730b24318818c2),(341,p 0x1b294a1073891c318818c2),(114,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step67853 : Forces 14 118 12 [1,4,0,0,9,0,11,3,7,0,0,6,2] [] Required := by
  refine priced 10001 [(96,p 0x6db35491aa40b51ca9262933c618830c2),(478,p 0x6db35491aa40b51c992629134518828c2),(96,p 0x36a94a48a52088c628b24418820c2),(670,p 0x1b54a52478c628b24318818c2),(239,p 0x17294a0c63091c318818c2)] ?_
  decide +kernel

theorem step67854 : Forces 14 118 12 [1,4,0,0,9,0,0,3,7,11,0,6,2] [] Required := by
  refine priced 10000 [(462,p 0x6cd5a86ad235682ea94629134618830c2),(307,p 0x6cd5a86ad235682e990628d2c518828c2)] ?_
  decide +kernel

theorem step67855 : Forces 14 118 12 [1,4,0,0,9,0,0,3,7,0,11,6,2] [] Required := by
  refine priced 9997 [(220,p 0x366a9235482e992629134618830c2),(220,p 0x366a9235482e992628f34518828c2),(219,p 0x366a9235482a992628f34518828c2),(989,p 0x294a2268c628b1c318818c2),(110,p 0x3c63182108)] ?_
  decide +kernel

theorem step35710 : Forces 14 118 11 [1,4,0,0,9,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step67849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67850⟩, step67851⟩, True.intro⟩, step67852⟩, step67853⟩, True.intro⟩, True.intro⟩, step67854⟩, step67855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18921 : Forces 14 118 10 [1,4,0,0,9,0,0,3,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step35710
  decide +kernel

theorem step67856 : Forces 14 118 12 [1,4,0,0,0,9,0,3,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step67857 : Forces 14 118 12 [1,4,11,0,0,9,0,3,7,0,0,6,2] [] Required := by
  refine priced 9999 [(526,p 0x6db35491aa41528e62678c41862083102),(527,p 0x6d7294914a41320e61a58841842082102),(526,p 0x36529420e71a2108)] ?_
  decide +kernel

theorem step67858 : Forces 14 118 12 [1,4,0,11,0,9,0,3,7,0,0,6,2] [] Required := by
  refine priced 10005 [(556,p 0x6db35491aa41528e626414834618830c2),(555,p 0x6d7294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step67859 : Forces 14 118 12 [1,4,0,0,11,9,0,3,7,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x6db35491aa41528e612729134618830c2),(666,p 0x1b294a1073891c318818c2)] ?_
  decide +kernel

theorem step67860 : Forces 14 118 12 [1,4,0,0,0,9,11,3,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x1b5ca52452903cb24318818c2)] ?_
  decide +kernel

theorem step67861 : Forces 14 118 12 [1,4,0,0,0,9,0,3,7,11,0,6,2] [] Required := by
  refine priced 9998 [(323,p 0x6cd5a86ad235682e51cc55334618830c2),(483,p 0x6cd5a86ad235682a51cc44d2c518828c2)] ?_
  decide +kernel

theorem step114340 : Forces 14 118 13 [1,4,0,0,0,9,0,3,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step114341 : Forces 14 118 13 [1,4,12,0,0,9,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step151032 : Forces 14 118 14 [1,4,0,12,0,9,0,3,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151033 : Forces 14 118 14 [1,4,13,12,0,9,0,3,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168577 : Forces 14 118 15 [1,4,0,12,13,9,0,3,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168578 : Forces 14 118 15 [1,4,14,12,13,9,0,3,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168579 : Forces 14 118 15 [1,4,0,12,13,9,14,3,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step168580 : Forces 14 118 15 [1,4,0,12,13,9,0,3,7,14,11,6,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step151034 : Forces 14 118 14 [1,4,0,12,13,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step168577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168579⟩, True.intro⟩, True.intro⟩, step168580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151035 : Forces 14 118 14 [1,4,0,12,0,9,13,3,7,0,11,6,2] [] Required := by
  refine priced 9996 [(533,p 0xd9aa48d5205a8e294626414834618830c2),(400,p 0x2e529229481a294824418820c2),(400,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151036 : Forces 14 118 14 [1,4,0,12,0,9,0,3,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114342 : Forces 14 118 13 [1,4,0,12,0,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step151032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151033⟩, True.intro⟩, step151034⟩, True.intro⟩, step151035⟩, True.intro⟩, True.intro⟩, step151036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114343 : Forces 14 118 13 [1,4,0,0,12,9,0,3,7,0,11,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b35491aa41728e612729134618830c2),(1,p 0x294a1073891c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step114344 : Forces 14 118 13 [1,4,0,0,0,9,12,3,7,0,11,6,2] [] Required := by
  refine priced 2499 [(111,p 0x1b35491aa40d51c5a8c4d12c518828c2),(500,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step114345 : Forces 14 118 13 [1,4,0,0,0,9,0,3,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step67862 : Forces 14 118 12 [1,4,0,0,0,9,0,3,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step114340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114341⟩, step114342⟩, step114343⟩, True.intro⟩, step114344⟩, True.intro⟩, True.intro⟩, step114345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35711 : Forces 14 118 11 [1,4,0,0,0,9,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step67856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67857⟩, step67858⟩, step67859⟩, True.intro⟩, step67860⟩, True.intro⟩, True.intro⟩, step67861⟩, step67862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18922 : Forces 14 118 10 [1,4,0,0,0,9,0,3,7,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step35711
  decide +kernel

theorem step18923 : Forces 14 118 10 [1,4,0,0,0,0,9,3,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a3934cf2c518828c2),(1,p 0x36a94a4912cb24318818c2)] ?_
  decide +kernel

theorem step18924 : Forces 14 118 10 [1,4,0,0,0,0,0,3,7,9,0,6,2] [] Required := by
  refine priced 9999 [(131,p 0xd9ab50d5a46ad05d54cf34518828c2),(196,p 0xd9ab50d5a462d055544f34518828c2),(392,p 0xd9ab50d5a45ad055344f34518828c2),(196,p 0xd9ab50d5a45ad055344d2c518828c2),(65,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step18925 : Forces 14 118 10 [1,4,0,0,0,0,0,3,7,0,9,6,2] [] Required := by
  refine priced 9999 [(714,p 0x6cd5246a905534cf34518828c2),(715,p 0x529444d2c91c318818c2),(714,p 0x79a59218c6),(714,p 0x63182108)] ?_
  decide +kernel

theorem step9778 : Forces 14 118 9 [1,4,0,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step18918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18919⟩, step18920⟩, step18921⟩, step18922⟩, step18923⟩, True.intro⟩, True.intro⟩, step18924⟩, step18925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4124 : Forces 14 118 8 [1,4,0,0,0,0,0,3,7,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9778
  decide +kernel

theorem step18926 : Forces 14 118 10 [1,4,0,0,0,0,0,3,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step35712 : Forces 14 118 11 [1,4,9,0,0,0,0,3,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step35713 : Forces 14 118 11 [1,4,9,10,0,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(444,p 0x6cd5a8b96941545118a40a51852882942),(112,p 0x6cd5a8b96941544f18a40a51852882942),(333,p 0x6cd5a8a94941544f18a40a51852882942),(111,p 0x6cd5a8a94941544d14a40a51852882942),(444,p 0xd9ab51529282689a2948),(223,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step67863 : Forces 14 118 12 [1,4,9,0,10,0,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step67864 : Forces 14 118 12 [1,4,9,11,10,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step114346 : Forces 14 118 13 [1,4,9,0,10,11,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114347 : Forces 14 118 13 [1,4,9,12,10,11,0,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step183397 : Forces 14 118 17 [1,4,9,0,10,11,12,3,0,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step183398 : Forces 14 118 17 [1,4,9,16,10,11,12,3,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step183399 : Forces 14 118 17 [1,4,9,0,10,11,12,3,16,7,0,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step183400 : Forces 14 118 17 [1,4,9,0,10,11,12,3,0,7,16,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step177807 : Forces 14 118 16 [1,4,9,0,10,11,12,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step183397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183399⟩, True.intro⟩, step183400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168581 : Forces 14 118 15 [1,4,9,0,10,11,12,3,0,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step177807
  decide +kernel

theorem step151037 : Forces 14 118 14 [1,4,9,0,10,11,12,3,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168581
  decide +kernel

theorem step114348 : Forces 14 118 13 [1,4,9,0,10,11,12,3,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151037
  decide +kernel

theorem step114349 : Forces 14 118 13 [1,4,9,0,10,11,0,3,12,7,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114350 : Forces 14 118 13 [1,4,9,0,10,11,0,3,0,7,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step67865 : Forces 14 118 12 [1,4,9,0,10,11,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114347⟩, True.intro⟩, True.intro⟩, step114348⟩, True.intro⟩, step114349⟩, True.intro⟩, step114350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67866 : Forces 14 118 12 [1,4,9,0,10,0,11,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67867 : Forces 14 118 12 [1,4,9,0,10,0,0,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step67868 : Forces 14 118 12 [1,4,9,0,10,0,0,3,0,7,11,6,2] [] Required := by
  refine priced 10 [(1,p 0xb96941544831468a41852082902),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step35714 : Forces 14 118 11 [1,4,9,0,10,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67864⟩, True.intro⟩, step67865⟩, step67866⟩, True.intro⟩, step67867⟩, True.intro⟩, step67868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67869 : Forces 14 118 12 [1,4,9,0,0,10,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67870 : Forces 14 118 12 [1,4,9,11,0,10,0,3,0,7,0,6,2] [] Required := by
  refine priced 9999 [(244,p 0x366ad454a4a0a92731118a40c51852882942),(1341,p 0xd9ab51529282641cc3462902946),(122,p 0x6cb5a8a94941320e61a2948),(488,p 0x992940739c294a)] ?_
  decide +kernel

theorem step114351 : Forces 14 118 13 [1,4,9,0,11,10,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114352 : Forces 14 118 13 [1,4,9,12,11,10,0,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step183401 : Forces 14 118 17 [1,4,9,0,11,10,12,3,0,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step183402 : Forces 14 118 17 [1,4,9,16,11,10,12,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step185744 : Forces 14 118 18 [1,4,9,0,11,10,12,3,16,7,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185745 : Forces 14 118 18 [1,4,9,17,11,10,12,3,16,7,0,6,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step185746 : Forces 14 118 18 [1,4,9,0,11,10,12,3,16,7,17,6,2] [] Required := by
  refine collision 5 8 10 13 25 ?_
  decide +kernel

theorem step183403 : Forces 14 118 17 [1,4,9,0,11,10,12,3,16,7,0,6,2] [] Required := by
  refine splitGap ?_ step185744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183404 : Forces 14 118 17 [1,4,9,0,11,10,12,3,0,7,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step177808 : Forces 14 118 16 [1,4,9,0,11,10,12,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step183401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183403⟩, True.intro⟩, step183404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168582 : Forces 14 118 15 [1,4,9,0,11,10,12,3,0,7,0,6,2] [] Required := by
  refine advance 6 8 ?_ step177808
  decide +kernel

theorem step151038 : Forces 14 118 14 [1,4,9,0,11,10,12,3,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168582
  decide +kernel

theorem step114353 : Forces 14 118 13 [1,4,9,0,11,10,12,3,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151038
  decide +kernel

theorem step114354 : Forces 14 118 13 [1,4,9,0,11,10,0,3,12,7,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114355 : Forces 14 118 13 [1,4,9,0,11,10,0,3,0,7,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a525044839858841842082102),(833,p 0xa94941120e6122106)] ?_
  decide +kernel

theorem step67871 : Forces 14 118 12 [1,4,9,0,11,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114352⟩, True.intro⟩, True.intro⟩, step114353⟩, True.intro⟩, step114354⟩, True.intro⟩, step114355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67872 : Forces 14 118 12 [1,4,9,0,0,10,11,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67873 : Forces 14 118 12 [1,4,9,0,0,10,0,3,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step67874 : Forces 14 118 12 [1,4,9,0,0,10,0,3,0,7,11,6,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35715 : Forces 14 118 11 [1,4,9,0,0,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67870⟩, step67871⟩, True.intro⟩, step67872⟩, True.intro⟩, step67873⟩, True.intro⟩, step67874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35716 : Forces 14 118 11 [1,4,9,0,0,0,10,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step35717 : Forces 14 118 11 [1,4,9,0,0,0,0,3,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step35718 : Forces 14 118 11 [1,4,9,0,0,0,0,3,0,7,10,6,2] [] Required := by
  refine priced 10000 [(526,p 0x1529282689e68841842082102),(1053,p 0x1529282279a58841842082102),(526,p 0x1325282279a2108),(1053,p 0x1325282269a2108)] ?_
  decide +kernel

theorem step18927 : Forces 14 118 10 [1,4,9,0,0,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step35712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35713⟩, step35714⟩, step35715⟩, step35716⟩, True.intro⟩, step35717⟩, True.intro⟩, step35718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35719 : Forces 14 118 11 [1,4,0,9,0,0,0,3,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step35720 : Forces 14 118 11 [1,4,10,9,0,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(444,p 0x6cd5a8b96941545118a40a51852882942),(112,p 0x6cd5a8b96941544f18a40a51852882942),(333,p 0x6cd5a8a94941544f18a40a51852882942),(111,p 0x6cd5a8a94941544d14a40a51852882942),(444,p 0xd9ab51529282689a2948),(223,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step67875 : Forces 14 118 12 [1,4,0,9,10,0,0,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step67876 : Forces 14 118 12 [1,4,11,9,10,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step114356 : Forces 14 118 13 [1,4,0,9,10,11,0,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114357 : Forces 14 118 13 [1,4,12,9,10,11,0,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step114358 : Forces 14 118 13 [1,4,0,9,10,11,12,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a940a49c524c34618830c2),(833,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114359 : Forces 14 118 13 [1,4,0,9,10,11,0,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step114360 : Forces 14 118 13 [1,4,0,9,10,11,0,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67877 : Forces 14 118 12 [1,4,0,9,10,11,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114358⟩, True.intro⟩, step114359⟩, True.intro⟩, step114360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114361 : Forces 14 118 13 [1,4,0,9,10,0,11,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114362 : Forces 14 118 13 [1,4,12,9,10,0,11,3,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step114363 : Forces 14 118 13 [1,4,0,9,10,12,11,3,0,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8c96940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114364 : Forces 14 118 13 [1,4,0,9,10,0,11,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step114365 : Forces 14 118 13 [1,4,0,9,10,0,11,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step67878 : Forces 14 118 12 [1,4,0,9,10,0,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114362⟩, True.intro⟩, True.intro⟩, step114363⟩, True.intro⟩, True.intro⟩, step114364⟩, True.intro⟩, step114365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67879 : Forces 14 118 12 [1,4,0,9,10,0,0,3,11,7,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x366ad435691ab415548314398834518828c2),(555,p 0x366ad4356916b4154c8314398834518828c2),(159,p 0x366ad4356916b4154c831431882c518828c2),(79,p 0x6cb5a8aa2318a24418820c2),(159,p 0x6cb5a89a2318a24418820c2)] ?_
  decide +kernel

theorem step67880 : Forces 14 118 12 [1,4,0,9,10,0,0,3,0,7,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step35721 : Forces 14 118 11 [1,4,0,9,10,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67876⟩, True.intro⟩, True.intro⟩, step67877⟩, step67878⟩, True.intro⟩, step67879⟩, True.intro⟩, step67880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35722 : Forces 14 118 11 [1,4,0,9,0,10,0,3,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step67881 : Forces 14 118 12 [1,4,0,9,0,0,10,3,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step67882 : Forces 14 118 12 [1,4,11,9,0,0,10,3,0,7,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e44f18a40a51852882942),(834,p 0xd9ab51529281293913452902946)] ?_
  decide +kernel

theorem step114366 : Forces 14 118 13 [1,4,0,9,11,0,10,3,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114367 : Forces 14 118 13 [1,4,12,9,11,0,10,3,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e4c83143188),(1,p 0x1b356a2e5250292722418a),(1,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step114368 : Forces 14 118 13 [1,4,0,9,11,12,10,3,0,7,0,6,2] [] Required := by
  refine priced 9996 [(222,p 0xd9ab51b352816938a4984a4a34618830c2),(222,p 0x6cd5a8b96940a49c4a4c2c518828c2),(889,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step114369 : Forces 14 118 13 [1,4,0,9,11,0,10,3,12,7,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xd9ab50b5a45ad04c831431882c518820c2)] ?_
  decide +kernel

theorem step114370 : Forces 14 118 13 [1,4,0,9,11,0,10,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step67883 : Forces 14 118 12 [1,4,0,9,11,0,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step114366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114367⟩, True.intro⟩, True.intro⟩, step114368⟩, True.intro⟩, True.intro⟩, step114369⟩, True.intro⟩, step114370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67884 : Forces 14 118 12 [1,4,0,9,0,11,10,3,0,7,0,6,2] [] Required := by
  refine priced 10001 [(267,p 0x366ad46cd4a05a4e292626414834618830c2),(133,p 0x366ad45ca4a0524e25262239482c518828c2),(933,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step67885 : Forces 14 118 12 [1,4,0,9,0,0,10,3,11,7,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x1b356a1ab48d5a0aa2394834518828c2),(555,p 0x1b356a1ab48b5a09a2394834518828c2),(159,p 0x1b356a1ab48b5a09a231482c518828c2),(238,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step67886 : Forces 14 118 12 [1,4,0,9,0,0,10,3,0,7,11,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a241482c518828c2),(577,p 0xa94940949c89e314824418820c2),(64,p 0xa94940949c89a294824418820c2),(513,p 0x294a)] ?_
  decide +kernel

theorem step35723 : Forces 14 118 11 [1,4,0,9,0,0,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step67881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67882⟩, True.intro⟩, step67883⟩, step67884⟩, True.intro⟩, True.intro⟩, step67885⟩, True.intro⟩, step67886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35724 : Forces 14 118 11 [1,4,0,9,0,0,0,3,10,7,0,6,2] [] Required := by
  refine priced 10001 [(523,p 0x6cd5a86ad235682eaa6414834618830c2),(163,p 0x6cd5a86ad235682a99a31482c518828c2),(115,p 0x1b2d6a2689a294824418820c2),(147,p 0x356b2689a294824418820c2),(114,p 0x356b22696294824418820c2)] ?_
  decide +kernel

theorem step35725 : Forces 14 118 11 [1,4,0,9,0,0,0,3,0,7,10,6,2] [] Required := by
  refine priced 9996 [(370,p 0x1b35282a9a241482c518828c2),(741,p 0x1529282689e314824418820c2),(370,p 0x1529282289a314824418820c2)] ?_
  decide +kernel

theorem step18928 : Forces 14 118 10 [1,4,0,9,0,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step35719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35720⟩, True.intro⟩, step35721⟩, step35722⟩, step35723⟩, True.intro⟩, step35724⟩, True.intro⟩, step35725⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
