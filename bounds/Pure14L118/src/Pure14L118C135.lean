import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13522 : Forces 14 118 10 [1,6,0,0,0,0,0,4,8,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step25925 : Forces 14 118 11 [1,6,9,0,0,0,0,4,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a278c41852082902),(2,p 0xdb6529229482689e68841842082102),(2,p 0x1b294a2279a2108)] ?_
  decide +kernel

theorem step25926 : Forces 14 118 11 [1,6,9,10,0,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step47990 : Forces 14 118 12 [1,6,9,0,10,0,0,4,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step47991 : Forces 14 118 12 [1,6,9,11,10,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step132678 : Forces 14 118 14 [1,6,9,0,10,11,0,4,8,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step132679 : Forces 14 118 14 [1,6,9,13,10,11,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x36d9aa48d520a92730939439c8),(476,p 0xdaa529229482641cc),(318,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step132680 : Forces 14 118 14 [1,6,9,0,10,11,13,4,8,0,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step132681 : Forces 14 118 14 [1,6,9,0,10,11,0,4,8,13,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132682 : Forces 14 118 14 [1,6,9,0,10,11,0,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step86274 : Forces 14 118 13 [1,6,9,0,10,11,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step132678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132679⟩, True.intro⟩, True.intro⟩, step132680⟩, True.intro⟩, True.intro⟩, step132681⟩, step132682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47992 : Forces 14 118 12 [1,6,9,0,10,11,0,4,8,0,0,2,3] [] Required := by
  refine advance 7 9 ?_ step86274
  decide +kernel

theorem step47993 : Forces 14 118 12 [1,6,9,0,10,0,11,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step47994 : Forces 14 118 12 [1,6,9,0,10,0,0,4,8,11,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step47995 : Forces 14 118 12 [1,6,9,0,10,0,0,4,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25927 : Forces 14 118 11 [1,6,9,0,10,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47991⟩, True.intro⟩, step47992⟩, step47993⟩, True.intro⟩, True.intro⟩, step47994⟩, step47995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47996 : Forces 14 118 12 [1,6,9,0,0,10,0,4,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step47997 : Forces 14 118 12 [1,6,9,11,0,10,0,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step132683 : Forces 14 118 14 [1,6,9,0,11,10,0,4,8,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step132684 : Forces 14 118 14 [1,6,9,13,11,10,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x36d9aa48d520a92730939439c8),(476,p 0xdaa529229482641cc),(318,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step132685 : Forces 14 118 14 [1,6,9,0,11,10,13,4,8,0,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step132686 : Forces 14 118 14 [1,6,9,0,11,10,0,4,8,13,0,2,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step132687 : Forces 14 118 14 [1,6,9,0,11,10,0,4,8,0,13,2,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step86275 : Forces 14 118 13 [1,6,9,0,11,10,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step132683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132684⟩, True.intro⟩, True.intro⟩, step132685⟩, True.intro⟩, True.intro⟩, step132686⟩, step132687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47998 : Forces 14 118 12 [1,6,9,0,11,10,0,4,8,0,0,2,3] [] Required := by
  refine advance 7 9 ?_ step86275
  decide +kernel

theorem step47999 : Forces 14 118 12 [1,6,9,0,0,10,11,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step48000 : Forces 14 118 12 [1,6,9,0,0,10,0,4,8,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48001 : Forces 14 118 12 [1,6,9,0,0,10,0,4,8,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step25928 : Forces 14 118 11 [1,6,9,0,0,10,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step47996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47997⟩, step47998⟩, True.intro⟩, step47999⟩, True.intro⟩, True.intro⟩, step48000⟩, step48001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25929 : Forces 14 118 11 [1,6,9,0,0,0,10,4,8,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0xdaa52922948226922106),(1,p 0x6d529491a5922106),(1,p 0x1b294a1a5922106),(1,p 0x5ca5286962108),(3,p 0xa5286962108)] ?_
  decide +kernel

theorem step25930 : Forces 14 118 11 [1,6,9,0,0,0,0,4,8,10,0,2,3] [] Required := by
  refine priced 40 [(1,p 0x6cd5a86ad235682aaa678c41862083102),(1,p 0x6cd5a86ad235682aaa678c41852082902),(1,p 0x6cd5a86ad235682a9a268c41852082902),(1,p 0x1b2d6a2689a58841842082102),(1,p 0x226962108)] ?_
  decide +kernel

theorem step25931 : Forces 14 118 11 [1,6,9,0,0,0,0,4,8,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13523 : Forces 14 118 10 [1,6,9,0,0,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25926⟩, step25927⟩, step25928⟩, step25929⟩, True.intro⟩, True.intro⟩, step25930⟩, step25931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25932 : Forces 14 118 11 [1,6,0,9,0,0,0,4,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step25933 : Forces 14 118 11 [1,6,10,9,0,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xdaa529229482689a2948),(2,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step25934 : Forces 14 118 11 [1,6,0,9,10,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 9997 [(298,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db35491aa4154c9314418834518828c2),(119,p 0x36a94a48a5209a2318a2c418820c2),(119,p 0x1b294a26318c24318818c2),(238,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step48002 : Forces 14 118 12 [1,6,0,9,0,10,0,4,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step48003 : Forces 14 118 12 [1,6,11,9,0,10,0,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(1333,p 0xdb6529229482641cc3462902946),(667,p 0xdaa529229482641cc3462902946)] ?_
  decide +kernel

theorem step48004 : Forces 14 118 12 [1,6,0,9,11,10,0,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48005 : Forces 14 118 12 [1,6,0,9,0,10,11,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48006 : Forces 14 118 12 [1,6,0,9,0,10,0,4,8,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48007 : Forces 14 118 12 [1,6,0,9,0,10,0,4,8,0,11,2,3] [] Required := by
  refine priced 10001 [(645,p 0x1b35491aa41524e622394834518828c2),(323,p 0x19294914a41320e61a314824418820c2),(1613,p 0xe738529418c6)] ?_
  decide +kernel

theorem step25935 : Forces 14 118 11 [1,6,0,9,0,10,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step48002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48003⟩, True.intro⟩, step48004⟩, True.intro⟩, step48005⟩, True.intro⟩, True.intro⟩, step48006⟩, step48007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25936 : Forces 14 118 11 [1,6,0,9,0,0,10,4,8,0,0,2,3] [] Required := by
  refine priced 33 [(2,p 0x6db35491aa40a51c9a6414834518828c2),(2,p 0x36a94a48a52089a294824418820c2),(1,p 0x36529434529418c6)] ?_
  decide +kernel

theorem step25937 : Forces 14 118 11 [1,6,0,9,0,0,0,4,8,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x6cd5a86ad231682aaa2394834518828c2)] ?_
  decide +kernel

theorem step25938 : Forces 14 118 11 [1,6,0,9,0,0,0,4,8,0,10,2,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step13524 : Forces 14 118 10 [1,6,0,9,0,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25933⟩, True.intro⟩, step25934⟩, step25935⟩, step25936⟩, True.intro⟩, True.intro⟩, step25937⟩, step25938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25939 : Forces 14 118 11 [1,6,0,0,9,0,0,4,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step48008 : Forces 14 118 12 [1,6,10,0,9,0,0,4,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step48009 : Forces 14 118 12 [1,6,10,11,9,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 10000 [(531,p 0x36d9aa48d520aa6498a20c40c61863083182),(354,p 0x36b94a48a5209a2318a),(88,p 0x36b94a48a52099a318a),(354,p 0x36a94a48a52099a318a),(266,p 0x1b294a22318c)] ?_
  decide +kernel

theorem step48010 : Forces 14 118 12 [1,6,10,0,9,11,0,4,8,0,0,2,3] [] Required := by
  refine priced 10004 [(333,p 0x36d9aa48d520a94730939488c41862083102),(334,p 0x36d9aa48d520a92730939478c41862083102),(1000,p 0xc94a50839c2108)] ?_
  decide +kernel

theorem step48011 : Forces 14 118 12 [1,6,10,0,9,0,11,4,8,0,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x36d98a48a520528e4c831468a41852082902),(769,p 0x6d5294914a41118c5162106),(770,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step48012 : Forces 14 118 12 [1,6,10,0,9,0,0,4,8,11,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step48013 : Forces 14 118 12 [1,6,10,0,9,0,0,4,8,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25940 : Forces 14 118 11 [1,6,10,0,9,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step48008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48009⟩, True.intro⟩, step48010⟩, step48011⟩, True.intro⟩, True.intro⟩, step48012⟩, step48013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25941 : Forces 14 118 11 [1,6,0,10,9,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 9997 [(298,p 0x6db35491aa4154c9314418834618830c2),(416,p 0x6db35491aa4154c9314418834518828c2),(119,p 0x36a94a48a5209a2318a2c418820c2),(119,p 0x1b294a26318c24318818c2),(238,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step25942 : Forces 14 118 11 [1,6,0,0,9,10,0,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25943 : Forces 14 118 11 [1,6,0,0,9,0,10,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa40a51c992629134518828c2),(666,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step25944 : Forces 14 118 11 [1,6,0,0,9,0,0,4,8,10,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step25945 : Forces 14 118 11 [1,6,0,0,9,0,0,4,8,0,10,2,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step13525 : Forces 14 118 10 [1,6,0,0,9,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25940⟩, step25941⟩, True.intro⟩, step25942⟩, step25943⟩, True.intro⟩, True.intro⟩, step25944⟩, step25945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25946 : Forces 14 118 11 [1,6,0,0,0,9,0,4,8,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step48014 : Forces 14 118 12 [1,6,10,0,0,9,0,4,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step48015 : Forces 14 118 12 [1,6,10,11,0,9,0,4,8,0,0,2,3] [] Required := by
  refine priced 10001 [(513,p 0x36d9aa48d520a9273131ca40c51862883142),(769,p 0x6d7294914a41320e61a2948),(256,p 0xd94a50839c314a)] ?_
  decide +kernel

theorem step48016 : Forces 14 118 12 [1,6,10,0,11,9,0,4,8,0,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939488c41862083102),(666,p 0xd94a50839c2108)] ?_
  decide +kernel

theorem step48017 : Forces 14 118 12 [1,6,10,0,0,9,11,4,8,0,0,2,3] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa48c520528e29462678e41862083102),(357,p 0xdb2529229481e68841842082102),(1429,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step48018 : Forces 14 118 12 [1,6,10,0,0,9,0,4,8,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48019 : Forces 14 118 12 [1,6,10,0,0,9,0,4,8,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25947 : Forces 14 118 11 [1,6,10,0,0,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step48014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48015⟩, step48016⟩, True.intro⟩, step48017⟩, True.intro⟩, True.intro⟩, step48018⟩, step48019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48020 : Forces 14 118 12 [1,6,0,10,0,9,0,4,8,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132688 : Forces 14 118 14 [1,6,11,10,0,9,0,4,8,0,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step132689 : Forces 14 118 14 [1,6,11,10,13,9,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x36d9aa48d520a92730939439c8),(476,p 0xdaa529229482641cc),(318,p 0x6ca52841ce)] ?_
  decide +kernel

theorem step132690 : Forces 14 118 14 [1,6,11,10,0,9,13,4,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step132691 : Forces 14 118 14 [1,6,11,10,0,9,0,4,8,13,0,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step132692 : Forces 14 118 14 [1,6,11,10,0,9,0,4,8,0,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step86276 : Forces 14 118 13 [1,6,11,10,0,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step132688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132689⟩, True.intro⟩, step132690⟩, True.intro⟩, True.intro⟩, step132691⟩, step132692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48021 : Forces 14 118 12 [1,6,11,10,0,9,0,4,8,0,0,2,3] [] Required := by
  refine advance 7 9 ?_ step86276
  decide +kernel

theorem step48022 : Forces 14 118 12 [1,6,0,10,11,9,0,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step48023 : Forces 14 118 12 [1,6,0,10,0,9,11,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36d9aa48d520528e294626414834518828c2),(416,p 0xdb6529229481e314824418820c2),(834,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step48024 : Forces 14 118 12 [1,6,0,10,0,9,0,4,8,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48025 : Forces 14 118 12 [1,6,0,10,0,9,0,4,8,0,11,2,3] [] Required := by
  refine priced 10001 [(645,p 0x1b35491aa41524e622394834518828c2),(323,p 0x19294914a41320e61a314824418820c2),(1613,p 0xe738529418c6)] ?_
  decide +kernel

theorem step25948 : Forces 14 118 11 [1,6,0,10,0,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step48020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48021⟩, True.intro⟩, step48022⟩, True.intro⟩, step48023⟩, True.intro⟩, True.intro⟩, step48024⟩, step48025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25949 : Forces 14 118 11 [1,6,0,0,10,9,0,4,8,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25950 : Forces 14 118 11 [1,6,0,0,0,9,10,4,8,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step25951 : Forces 14 118 11 [1,6,0,0,0,9,0,4,8,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25952 : Forces 14 118 11 [1,6,0,0,0,9,0,4,8,0,10,2,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step13526 : Forces 14 118 10 [1,6,0,0,0,9,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step25946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25947⟩, step25948⟩, step25949⟩, True.intro⟩, step25950⟩, True.intro⟩, True.intro⟩, step25951⟩, step25952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13527 : Forces 14 118 10 [1,6,0,0,0,0,9,4,8,0,0,2,3] [] Required := by
  refine priced 9998 [(283,p 0xdb66a92354814a3934d134518828c2),(283,p 0xdb66a92314814a3934cf2c518828c2),(94,p 0xdb66292294814a39344d2c518828c2),(189,p 0x6d7294914a41134b24418820c2),(472,p 0x36a94a49134b24318818c2),(188,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step13528 : Forces 14 118 10 [1,6,0,0,0,0,0,4,8,9,0,2,3] [] Required := by
  refine priced 10005 [(385,p 0xd9ab50d5a462d055544f34518828c2),(192,p 0xd9ab50d5a45ad055344f34518828c2),(385,p 0xd9ab50d5a45ad055344d2c518828c2),(192,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step13529 : Forces 14 118 10 [1,6,0,0,0,0,0,4,8,0,9,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6cd5246a905534cf2c518828c2),(351,p 0x6cd52462905533cd2c518828c2),(1228,p 0x52943cd2c91c318818c2),(2105,p 0x1e6962108)] ?_
  decide +kernel

theorem step6405 : Forces 14 118 9 [1,6,0,0,0,0,0,4,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step13522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13523⟩, step13524⟩, step13525⟩, step13526⟩, step13527⟩, True.intro⟩, True.intro⟩, step13528⟩, step13529⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
