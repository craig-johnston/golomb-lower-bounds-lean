import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7634 : Forces 14 118 9 [1,3,0,0,0,0,0,5,6,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step7635 : Forces 14 118 9 [1,3,8,0,0,0,0,5,6,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step29290 : Forces 14 118 11 [1,3,0,8,0,0,0,5,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step29291 : Forces 14 118 11 [1,3,10,8,0,0,0,5,6,0,0,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xdae529229482689a2948),(1428,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step29292 : Forces 14 118 11 [1,3,0,8,10,0,0,5,6,0,0,7,2] [] Required := by
  refine priced 10003 [(571,p 0x6db35491aa4154c9314418834618830c2),(96,p 0x6db354916a4154c831439882c518828c2),(381,p 0x36b94a48a52099e318a24418820c2),(666,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step29293 : Forces 14 118 11 [1,3,0,8,0,10,0,5,6,0,0,7,2] [] Required := by
  refine priced 10005 [(278,p 0x6db35491aa41728e626414834618830c2),(278,p 0x6db35491aa41524e626414834618830c2),(555,p 0x6d7294914a41320e61a294824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step29294 : Forces 14 118 11 [1,3,0,8,0,0,10,5,6,0,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x6db35491aa40b51caa6494834618830c2),(166,p 0x6db35491aa40b51caa6414834518828c2),(834,p 0x36b94a48a52089a294824418820c2),(55,p 0x2d6b1a294a),(834,p 0xb5ac294a)] ?_
  decide +kernel

theorem step29295 : Forces 14 118 11 [1,3,0,8,0,0,0,5,6,10,0,7,2] [] Required := by
  refine priced 10002 [(300,p 0x6cd5a86ad235682eaa6414834618830c2),(86,p 0x6cd5a86ad235682aaa2414834618830c2),(129,p 0x6cd5a86ad235682a9a2394834518828c2),(86,p 0x6cd5a86ad22d682a9a2394834518828c2),(129,p 0x6cd5a86ad22d682a99a31482c518828c2),(343,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step93742 : Forces 14 118 13 [1,3,0,8,0,0,0,5,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step93743 : Forces 14 118 13 [1,3,12,8,0,0,0,5,6,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x2e52922948267962948)] ?_
  decide +kernel

theorem step136463 : Forces 14 118 14 [1,3,0,8,12,0,0,5,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step136464 : Forces 14 118 14 [1,3,13,8,12,0,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162897 : Forces 14 118 15 [1,3,0,8,12,13,0,5,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162898 : Forces 14 118 15 [1,3,14,8,12,13,0,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162899 : Forces 14 118 15 [1,3,0,8,12,13,14,5,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162900 : Forces 14 118 15 [1,3,0,8,12,13,0,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step136465 : Forces 14 118 14 [1,3,0,8,12,13,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162899⟩, True.intro⟩, True.intro⟩, step162900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162901 : Forces 14 118 15 [1,3,0,8,12,0,13,5,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162902 : Forces 14 118 15 [1,3,14,8,12,0,13,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174550 : Forces 14 118 16 [1,3,0,8,12,14,13,5,6,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174551 : Forces 14 118 16 [1,3,15,8,12,14,13,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174552 : Forces 14 118 16 [1,3,0,8,12,14,13,5,6,15,10,7,2] [] Required := by
  refine collision 3 6 9 13 34 ?_
  decide +kernel

theorem step162903 : Forces 14 118 15 [1,3,0,8,12,14,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step174550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162904 : Forces 14 118 15 [1,3,0,8,12,0,13,5,6,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136466 : Forces 14 118 14 [1,3,0,8,12,0,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162902⟩, True.intro⟩, True.intro⟩, step162903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136467 : Forces 14 118 14 [1,3,0,8,12,0,0,5,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step93744 : Forces 14 118 13 [1,3,0,8,12,0,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step136463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136464⟩, True.intro⟩, True.intro⟩, step136465⟩, step136466⟩, True.intro⟩, True.intro⟩, step136467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136468 : Forces 14 118 14 [1,3,0,8,0,12,0,5,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136469 : Forces 14 118 14 [1,3,13,8,0,12,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162905 : Forces 14 118 15 [1,3,0,8,13,12,0,5,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162906 : Forces 14 118 15 [1,3,14,8,13,12,0,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162907 : Forces 14 118 15 [1,3,0,8,13,12,14,5,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162908 : Forces 14 118 15 [1,3,0,8,13,12,0,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step136470 : Forces 14 118 14 [1,3,0,8,13,12,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162907⟩, True.intro⟩, True.intro⟩, step162908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162909 : Forces 14 118 15 [1,3,0,8,0,12,13,5,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162910 : Forces 14 118 15 [1,3,14,8,0,12,13,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174553 : Forces 14 118 16 [1,3,0,8,14,12,13,5,6,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174554 : Forces 14 118 16 [1,3,15,8,14,12,13,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174555 : Forces 14 118 16 [1,3,0,8,14,12,13,5,6,15,10,7,2] [] Required := by
  refine collision 3 6 9 13 34 ?_
  decide +kernel

theorem step162911 : Forces 14 118 15 [1,3,0,8,14,12,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step174553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162912 : Forces 14 118 15 [1,3,0,8,0,12,13,5,6,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136471 : Forces 14 118 14 [1,3,0,8,0,12,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162910⟩, True.intro⟩, step162911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136472 : Forces 14 118 14 [1,3,0,8,0,12,0,5,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step93745 : Forces 14 118 13 [1,3,0,8,0,12,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step136468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136469⟩, True.intro⟩, step136470⟩, True.intro⟩, step136471⟩, True.intro⟩, True.intro⟩, step136472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93746 : Forces 14 118 13 [1,3,0,8,0,0,12,5,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93747 : Forces 14 118 13 [1,3,0,8,0,0,0,5,6,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step54023 : Forces 14 118 12 [1,3,0,8,0,0,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step93742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93743⟩, True.intro⟩, step93744⟩, step93745⟩, step93746⟩, True.intro⟩, True.intro⟩, step93747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29296 : Forces 14 118 11 [1,3,0,8,0,0,0,5,6,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step54023
  decide +kernel

theorem step15730 : Forces 14 118 10 [1,3,0,8,0,0,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step29290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29291⟩, True.intro⟩, step29292⟩, step29293⟩, step29294⟩, True.intro⟩, True.intro⟩, step29295⟩, step29296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7636 : Forces 14 118 9 [1,3,0,8,0,0,0,5,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15730
  decide +kernel

theorem step29297 : Forces 14 118 11 [1,3,0,0,8,0,0,5,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step29298 : Forces 14 118 11 [1,3,10,0,8,0,0,5,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step29299 : Forces 14 118 11 [1,3,0,10,8,0,0,5,6,0,0,7,2] [] Required := by
  refine priced 10003 [(465,p 0x6db35491aa4154c9314418834618830c2),(233,p 0x6db354918a4154c931439882c518828c2),(581,p 0x1b54a52499a318a24318818c2),(116,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step29300 : Forces 14 118 11 [1,3,0,0,8,10,0,5,6,0,0,7,2] [] Required := by
  refine priced 10001 [(235,p 0x6db35491aa41728e612729134618830c2),(118,p 0x6db35491aa41524e612729134618830c2),(235,p 0x6db35491aa41524e612728f34618830c2),(118,p 0x6db354918a41524e612728f34618830c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step29301 : Forces 14 118 11 [1,3,0,0,8,0,10,5,6,0,0,7,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c992628f2c518828c2),(257,p 0x1b54a52478c628b24418820c2),(512,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step29302 : Forces 14 118 11 [1,3,0,0,8,0,0,5,6,10,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a86ad235682aa92628f34618830c2),(454,p 0x6cd5a86ad22d682a990628d2c518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step29303 : Forces 14 118 11 [1,3,0,0,8,0,0,5,6,0,10,7,2] [] Required := by
  refine priced 10004 [(345,p 0x366a9235482a992629134518828c2),(345,p 0x366a9235482a992628f34518828c2),(1034,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step15731 : Forces 14 118 10 [1,3,0,0,8,0,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step29297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29298⟩, step29299⟩, True.intro⟩, step29300⟩, step29301⟩, True.intro⟩, True.intro⟩, step29302⟩, step29303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7637 : Forces 14 118 9 [1,3,0,0,8,0,0,5,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15731
  decide +kernel

theorem step29304 : Forces 14 118 11 [1,3,0,0,0,8,0,5,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29305 : Forces 14 118 11 [1,3,10,0,0,8,0,5,6,0,0,7,2] [] Required := by
  refine priced 9996 [(571,p 0x6db35491aa41528e62678c41862083102),(286,p 0x6d7294914a41320e61a58841842082102),(857,p 0x32529420e7162108),(286,p 0x2d6b162108)] ?_
  decide +kernel

theorem step29306 : Forces 14 118 11 [1,3,0,10,0,8,0,5,6,0,0,7,2] [] Required := by
  refine priced 10002 [(333,p 0x6db35491aa41728e626414834618830c2),(167,p 0x6db35491aa41528e626394834618830c2),(667,p 0x6d7294914a41320e61a314824418820c2),(1000,p 0x5ad6)] ?_
  decide +kernel

theorem step29307 : Forces 14 118 11 [1,3,0,0,10,8,0,5,6,0,0,7,2] [] Required := by
  refine priced 10001 [(235,p 0x6db35491aa41728e612729134618830c2),(118,p 0x6db35491aa41524e612729134618830c2),(235,p 0x6db35491aa41524e612728f34618830c2),(118,p 0x6db354918a41524e612728f34618830c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step29308 : Forces 14 118 11 [1,3,0,0,0,8,10,5,6,0,0,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb524529044d24418820c2),(556,p 0x1b5ca524529044d24418820c2)] ?_
  decide +kernel

theorem step29309 : Forces 14 118 11 [1,3,0,0,0,8,0,5,6,10,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step93748 : Forces 14 118 13 [1,3,0,0,0,8,0,5,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step93749 : Forces 14 118 13 [1,3,12,0,0,8,0,5,6,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step136473 : Forces 14 118 14 [1,3,0,12,0,8,0,5,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136474 : Forces 14 118 14 [1,3,13,12,0,8,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162913 : Forces 14 118 15 [1,3,0,12,13,8,0,5,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162914 : Forces 14 118 15 [1,3,14,12,13,8,0,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162915 : Forces 14 118 15 [1,3,0,12,13,8,14,5,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162916 : Forces 14 118 15 [1,3,0,12,13,8,0,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step136475 : Forces 14 118 14 [1,3,0,12,13,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162915⟩, True.intro⟩, True.intro⟩, step162916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162917 : Forces 14 118 15 [1,3,0,12,0,8,13,5,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162918 : Forces 14 118 15 [1,3,14,12,0,8,13,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162919 : Forces 14 118 15 [1,3,0,12,14,8,13,5,6,0,10,7,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step162920 : Forces 14 118 15 [1,3,0,12,0,8,13,5,6,14,10,7,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step136476 : Forces 14 118 14 [1,3,0,12,0,8,13,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162918⟩, True.intro⟩, step162919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136477 : Forces 14 118 14 [1,3,0,12,0,8,0,5,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step93750 : Forces 14 118 13 [1,3,0,12,0,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step136473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136474⟩, True.intro⟩, step136475⟩, True.intro⟩, step136476⟩, True.intro⟩, True.intro⟩, step136477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136478 : Forces 14 118 14 [1,3,0,0,12,8,0,5,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step136479 : Forces 14 118 14 [1,3,13,0,12,8,0,5,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162921 : Forces 14 118 15 [1,3,0,13,12,8,0,5,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162922 : Forces 14 118 15 [1,3,14,13,12,8,0,5,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162923 : Forces 14 118 15 [1,3,0,13,12,8,14,5,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162924 : Forces 14 118 15 [1,3,0,13,12,8,0,5,6,14,10,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step136480 : Forces 14 118 14 [1,3,0,13,12,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step162921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162923⟩, True.intro⟩, True.intro⟩, step162924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136481 : Forces 14 118 14 [1,3,0,0,12,8,13,5,6,0,10,7,2] [] Required := by
  refine priced 9997 [(571,p 0x6cd5246a902d4714a31134518828c2),(1429,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step136482 : Forces 14 118 14 [1,3,0,0,12,8,0,5,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step93751 : Forces 14 118 13 [1,3,0,0,12,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step136478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136479⟩, step136480⟩, True.intro⟩, True.intro⟩, step136481⟩, True.intro⟩, True.intro⟩, step136482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93752 : Forces 14 118 13 [1,3,0,0,0,8,12,5,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93753 : Forces 14 118 13 [1,3,0,0,0,8,0,5,6,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54024 : Forces 14 118 12 [1,3,0,0,0,8,0,5,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step93748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93749⟩, step93750⟩, step93751⟩, True.intro⟩, step93752⟩, True.intro⟩, True.intro⟩, step93753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29310 : Forces 14 118 11 [1,3,0,0,0,8,0,5,6,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step54024
  decide +kernel

theorem step15732 : Forces 14 118 10 [1,3,0,0,0,8,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step29304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29305⟩, step29306⟩, step29307⟩, True.intro⟩, step29308⟩, True.intro⟩, True.intro⟩, step29309⟩, step29310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7638 : Forces 14 118 9 [1,3,0,0,0,8,0,5,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15732
  decide +kernel

theorem step7639 : Forces 14 118 9 [1,3,0,0,0,0,8,5,6,0,0,7,2] [] Required := by
  refine priced 9999 [(256,p 0xdb66a922d4816a3934cf2c518828c2),(513,p 0xdb66a922d4814a3934cf2c518828c2),(128,p 0x6d7294914a4133cb24418820c2),(257,p 0x36a94a49134b24418820c2),(256,p 0xd94a50f2c91c318818c2),(128,p 0x2108)] ?_
  decide +kernel

theorem step7640 : Forces 14 118 9 [1,3,0,0,0,0,0,5,6,8,0,7,2] [] Required := by
  refine priced 10000 [(444,p 0xd9ab50d5a46ad05d54d134618830c2),(167,p 0xd9ab50d5a46ad055544d2c518828c2),(56,p 0xd9ab50c5a45ad055544d2c518828c2),(166,p 0xd9ab50c5a45ad055334d2c518828c2),(56,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step29311 : Forces 14 118 11 [1,3,0,0,0,0,0,5,6,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step29312 : Forces 14 118 11 [1,3,10,0,0,0,0,5,6,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step93754 : Forces 14 118 13 [1,3,0,10,0,0,0,5,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step93755 : Forces 14 118 13 [1,3,12,10,0,0,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136483 : Forces 14 118 14 [1,3,0,10,12,0,0,5,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step136484 : Forces 14 118 14 [1,3,13,10,12,0,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162925 : Forces 14 118 15 [1,3,0,10,12,13,0,5,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162926 : Forces 14 118 15 [1,3,14,10,12,13,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162927 : Forces 14 118 15 [1,3,0,10,12,13,14,5,6,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162928 : Forces 14 118 15 [1,3,0,10,12,13,0,5,6,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step136485 : Forces 14 118 14 [1,3,0,10,12,13,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162927⟩, True.intro⟩, True.intro⟩, step162928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136486 : Forces 14 118 14 [1,3,0,10,12,0,13,5,6,0,8,7,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520528e4c831439882c518828c2),(1333,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step136487 : Forces 14 118 14 [1,3,0,10,12,0,0,5,6,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step93756 : Forces 14 118 13 [1,3,0,10,12,0,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step136483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136484⟩, True.intro⟩, True.intro⟩, step136485⟩, step136486⟩, True.intro⟩, True.intro⟩, step136487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136488 : Forces 14 118 14 [1,3,0,10,0,12,0,5,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136489 : Forces 14 118 14 [1,3,13,10,0,12,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162929 : Forces 14 118 15 [1,3,0,10,13,12,0,5,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162930 : Forces 14 118 15 [1,3,14,10,13,12,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162931 : Forces 14 118 15 [1,3,0,10,13,12,14,5,6,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162932 : Forces 14 118 15 [1,3,0,10,13,12,0,5,6,14,8,7,2] [] Required := by
  refine collision 3 6 8 12 35 ?_
  decide +kernel

theorem step136490 : Forces 14 118 14 [1,3,0,10,13,12,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162931⟩, True.intro⟩, True.intro⟩, step162932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162933 : Forces 14 118 15 [1,3,0,10,0,12,13,5,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162934 : Forces 14 118 15 [1,3,14,10,0,12,13,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162935 : Forces 14 118 15 [1,3,0,10,14,12,13,5,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step162936 : Forces 14 118 15 [1,3,0,10,0,12,13,5,6,14,8,7,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step136491 : Forces 14 118 14 [1,3,0,10,0,12,13,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162934⟩, True.intro⟩, step162935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136492 : Forces 14 118 14 [1,3,0,10,0,12,0,5,6,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93757 : Forces 14 118 13 [1,3,0,10,0,12,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step136488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136489⟩, True.intro⟩, step136490⟩, True.intro⟩, step136491⟩, True.intro⟩, True.intro⟩, step136492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93758 : Forces 14 118 13 [1,3,0,10,0,0,12,5,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93759 : Forces 14 118 13 [1,3,0,10,0,0,0,5,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step54025 : Forces 14 118 12 [1,3,0,10,0,0,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step93754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93755⟩, True.intro⟩, step93756⟩, step93757⟩, step93758⟩, True.intro⟩, True.intro⟩, step93759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29313 : Forces 14 118 11 [1,3,0,10,0,0,0,5,6,0,8,7,2] [] Required := by
  refine advance 7 9 ?_ step54025
  decide +kernel

theorem step29314 : Forces 14 118 11 [1,3,0,0,10,0,0,5,6,0,8,7,2] [] Required := by
  refine priced 10004 [(690,p 0x366a9235482a992628f34518828c2),(1034,p 0x294a2268c628b1c318818c2),(345,p 0x3c63182108)] ?_
  decide +kernel

theorem step93760 : Forces 14 118 13 [1,3,0,0,0,10,0,5,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step93761 : Forces 14 118 13 [1,3,12,0,0,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136493 : Forces 14 118 14 [1,3,0,12,0,10,0,5,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136494 : Forces 14 118 14 [1,3,13,12,0,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162937 : Forces 14 118 15 [1,3,0,12,13,10,0,5,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162938 : Forces 14 118 15 [1,3,14,12,13,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162939 : Forces 14 118 15 [1,3,0,12,13,10,14,5,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step162940 : Forces 14 118 15 [1,3,0,12,13,10,0,5,6,14,8,7,2] [] Required := by
  refine collision 3 6 8 12 35 ?_
  decide +kernel

theorem step136495 : Forces 14 118 14 [1,3,0,12,13,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162939⟩, True.intro⟩, True.intro⟩, step162940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162941 : Forces 14 118 15 [1,3,0,12,0,10,13,5,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162942 : Forces 14 118 15 [1,3,14,12,0,10,13,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162943 : Forces 14 118 15 [1,3,0,12,14,10,13,5,6,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step162944 : Forces 14 118 15 [1,3,0,12,0,10,13,5,6,14,8,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step136496 : Forces 14 118 14 [1,3,0,12,0,10,13,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162942⟩, True.intro⟩, step162943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136497 : Forces 14 118 14 [1,3,0,12,0,10,0,5,6,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93762 : Forces 14 118 13 [1,3,0,12,0,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step136493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136494⟩, True.intro⟩, step136495⟩, True.intro⟩, step136496⟩, True.intro⟩, True.intro⟩, step136497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136498 : Forces 14 118 14 [1,3,0,0,12,10,0,5,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step136499 : Forces 14 118 14 [1,3,13,0,12,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162945 : Forces 14 118 15 [1,3,0,13,12,10,0,5,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162946 : Forces 14 118 15 [1,3,14,13,12,10,0,5,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162947 : Forces 14 118 15 [1,3,0,13,12,10,14,5,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step162948 : Forces 14 118 15 [1,3,0,13,12,10,0,5,6,14,8,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step136500 : Forces 14 118 14 [1,3,0,13,12,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step162945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162947⟩, True.intro⟩, True.intro⟩, step162948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136501 : Forces 14 118 14 [1,3,0,0,12,10,13,5,6,0,8,7,2] [] Required := by
  refine priced 9997 [(571,p 0x6cd5246a902d4714a31134518828c2),(1429,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step136502 : Forces 14 118 14 [1,3,0,0,12,10,0,5,6,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step93763 : Forces 14 118 13 [1,3,0,0,12,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step136498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136499⟩, step136500⟩, True.intro⟩, True.intro⟩, step136501⟩, True.intro⟩, True.intro⟩, step136502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93764 : Forces 14 118 13 [1,3,0,0,0,10,12,5,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93765 : Forces 14 118 13 [1,3,0,0,0,10,0,5,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54026 : Forces 14 118 12 [1,3,0,0,0,10,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step93760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93761⟩, step93762⟩, step93763⟩, True.intro⟩, step93764⟩, True.intro⟩, True.intro⟩, step93765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29315 : Forces 14 118 11 [1,3,0,0,0,10,0,5,6,0,8,7,2] [] Required := by
  refine advance 7 9 ?_ step54026
  decide +kernel

theorem step29316 : Forces 14 118 11 [1,3,0,0,0,0,10,5,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29317 : Forces 14 118 11 [1,3,0,0,0,0,0,5,6,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x55344f34518828c2),(2,p 0x4d13cd24418820c2),(2,p 0x44f3491c318818c2)] ?_
  decide +kernel

theorem step15733 : Forces 14 118 10 [1,3,0,0,0,0,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step29311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29312⟩, step29313⟩, step29314⟩, step29315⟩, step29316⟩, True.intro⟩, True.intro⟩, step29317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7641 : Forces 14 118 9 [1,3,0,0,0,0,0,5,6,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15733
  decide +kernel

theorem step3263 : Forces 14 118 8 [1,3,0,0,0,0,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step7634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7635⟩, step7636⟩, step7637⟩, step7638⟩, step7639⟩, True.intro⟩, True.intro⟩, step7640⟩, step7641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3264 : Forces 14 118 8 [1,3,0,0,0,0,0,5,0,6,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a365a5055344f34518828c2),(2,p 0x6db356a2a52504d13cd24418820c2),(2,p 0x1b356b264a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3265 : Forces 14 118 8 [1,3,7,0,0,0,0,5,0,6,0,0,2] [] Required := by
  refine priced 10000 [(417,p 0x36d9ab51b2d282a9a268c41852082902),(416,p 0x36d9ab5172d282a9a268a41852082902),(417,p 0x36d9ab51529282289a58841842082102),(833,p 0xd63079a294a)] ?_
  decide +kernel

theorem step3266 : Forces 14 118 8 [1,3,0,7,0,0,0,5,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51b2d282a9a2414834518828c2),(1,p 0x36d9ab51529282689a314824418820c2)] ?_
  decide +kernel

end Pure14L118
