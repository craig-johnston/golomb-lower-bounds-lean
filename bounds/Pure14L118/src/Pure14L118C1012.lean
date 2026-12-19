import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42527 : Forces 14 118 11 [3,1,0,9,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42528 : Forces 14 118 11 [3,1,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step42529 : Forces 14 118 11 [3,1,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step81234 : Forces 14 118 12 [3,1,0,9,0,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81235 : Forces 14 118 12 [3,1,11,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step81236 : Forces 14 118 12 [3,1,0,9,11,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c420c24418820c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step129325 : Forces 14 118 13 [3,1,0,9,0,10,6,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129326 : Forces 14 118 13 [3,1,12,9,0,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step129327 : Forces 14 118 13 [3,1,0,9,12,10,6,11,8,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step129328 : Forces 14 118 13 [3,1,0,9,0,10,6,11,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129329 : Forces 14 118 13 [3,1,0,9,0,10,6,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step81237 : Forces 14 118 12 [3,1,0,9,0,10,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129326⟩, True.intro⟩, step129327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129328⟩, step129329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81238 : Forces 14 118 12 [3,1,0,9,0,10,6,0,8,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81239 : Forces 14 118 12 [3,1,0,9,0,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42530 : Forces 14 118 11 [3,1,0,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81235⟩, True.intro⟩, step81236⟩, True.intro⟩, True.intro⟩, step81237⟩, True.intro⟩, step81238⟩, step81239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81240 : Forces 14 118 12 [3,1,0,9,0,0,6,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81241 : Forces 14 118 12 [3,1,11,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step81242 : Forces 14 118 12 [3,1,0,9,11,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x36d9aa48a520528e4c831439882c518828c2),(370,p 0x1b6cb52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step129330 : Forces 14 118 13 [3,1,0,9,0,11,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129331 : Forces 14 118 13 [3,1,12,9,0,11,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129332 : Forces 14 118 13 [3,1,0,9,12,11,6,10,8,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step129333 : Forces 14 118 13 [3,1,0,9,0,11,6,10,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129334 : Forces 14 118 13 [3,1,0,9,0,11,6,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step81243 : Forces 14 118 12 [3,1,0,9,0,11,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129331⟩, True.intro⟩, step129332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129333⟩, step129334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81244 : Forces 14 118 12 [3,1,0,9,0,0,6,10,8,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step81245 : Forces 14 118 12 [3,1,0,9,0,0,6,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42531 : Forces 14 118 11 [3,1,0,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81241⟩, True.intro⟩, step81242⟩, step81243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81244⟩, step81245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42532 : Forces 14 118 11 [3,1,0,9,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step81246 : Forces 14 118 12 [3,1,0,9,0,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81247 : Forces 14 118 12 [3,1,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step129335 : Forces 14 118 13 [3,1,0,9,11,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129336 : Forces 14 118 13 [3,1,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step129337 : Forces 14 118 13 [3,1,0,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 33 [(3,p 0x6cd524a948389418420a2c518828c2),(1,p 0x2e52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step129338 : Forces 14 118 13 [3,1,0,9,11,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step129339 : Forces 14 118 13 [3,1,0,9,11,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step81248 : Forces 14 118 12 [3,1,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step129335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129336⟩, True.intro⟩, True.intro⟩, step129337⟩, True.intro⟩, step129338⟩, True.intro⟩, step129339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81249 : Forces 14 118 12 [3,1,0,9,0,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step81250 : Forces 14 118 12 [3,1,0,9,0,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81251 : Forces 14 118 12 [3,1,0,9,0,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42533 : Forces 14 118 11 [3,1,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step81246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81247⟩, True.intro⟩, step81248⟩, step81249⟩, True.intro⟩, step81250⟩, True.intro⟩, step81251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22529 : Forces 14 118 10 [3,1,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42528⟩, True.intro⟩, step42529⟩, step42530⟩, True.intro⟩, step42531⟩, True.intro⟩, step42532⟩, step42533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42534 : Forces 14 118 11 [3,1,0,0,9,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step129340 : Forces 14 118 13 [3,1,10,0,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step129341 : Forces 14 118 13 [3,1,10,12,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step158806 : Forces 14 118 14 [3,1,10,0,9,12,6,0,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step158807 : Forces 14 118 14 [3,1,10,13,9,12,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step158808 : Forces 14 118 14 [3,1,10,0,9,12,6,13,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step158809 : Forces 14 118 14 [3,1,10,0,9,12,6,0,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step158810 : Forces 14 118 14 [3,1,10,0,9,12,6,0,8,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step129342 : Forces 14 118 13 [3,1,10,0,9,12,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step158806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158808⟩, True.intro⟩, step158809⟩, step158810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158811 : Forces 14 118 14 [3,1,10,0,9,0,6,12,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step158812 : Forces 14 118 14 [3,1,10,13,9,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10001 [(376,p 0x36d9aa48b520528e4c83143988),(422,p 0x36d98a48a520528e4c83143988),(94,p 0xdb65a924473143188),(235,p 0x6d9294922398a),(141,p 0x6d7294922398a),(47,p 0x1b294a1e318a),(93,p 0x6ca528398c),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158813 : Forces 14 118 14 [3,1,10,0,9,13,6,12,8,0,0,5,2] [] Required := by
  refine priced 10000 [(2222,p 0xdaa52922c420c2104),(1111,p 0x6ca5282108),(4445,p 0x5294)] ?_
  decide +kernel

theorem step158814 : Forces 14 118 14 [3,1,10,0,9,0,6,12,8,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a862d24c831468a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158815 : Forces 14 118 14 [3,1,10,0,9,0,6,12,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step129343 : Forces 14 118 13 [3,1,10,0,9,0,6,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step158811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158812⟩, True.intro⟩, step158813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158814⟩, step158815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129344 : Forces 14 118 13 [3,1,10,0,9,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831478a41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step129345 : Forces 14 118 13 [3,1,10,0,9,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10002 [(741,p 0x1b35492a520e4c831468a41852082902),(370,p 0x172949264a0e3c731458841842082102),(370,p 0xa52889083873182108),(741,p 0x294a1084073182108),(371,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step81252 : Forces 14 118 12 [3,1,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129341⟩, True.intro⟩, step129342⟩, True.intro⟩, step129343⟩, True.intro⟩, step129344⟩, step129345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42535 : Forces 14 118 11 [3,1,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step81252
  decide +kernel

theorem step42536 : Forces 14 118 11 [3,1,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x6db35492a520e4c831439882c518828c2),(555,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step81253 : Forces 14 118 12 [3,1,0,0,9,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step158816 : Forces 14 118 14 [3,1,11,0,9,10,6,0,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step158817 : Forces 14 118 14 [3,1,11,13,9,10,6,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step158818 : Forces 14 118 14 [3,1,11,0,9,10,6,13,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step158819 : Forces 14 118 14 [3,1,11,0,9,10,6,0,8,13,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1b356a1ab495290712830841478a41852082902),(477,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step158820 : Forces 14 118 14 [3,1,11,0,9,10,6,0,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step129346 : Forces 14 118 13 [3,1,11,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step158816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158818⟩, True.intro⟩, step158819⟩, step158820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81254 : Forces 14 118 12 [3,1,11,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129346
  decide +kernel

theorem step81255 : Forces 14 118 12 [3,1,0,11,9,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c420c24418820c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step81256 : Forces 14 118 12 [3,1,0,0,9,10,6,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step81257 : Forces 14 118 12 [3,1,0,0,9,10,6,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step81258 : Forces 14 118 12 [3,1,0,0,9,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42537 : Forces 14 118 11 [3,1,0,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81254⟩, step81255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81256⟩, True.intro⟩, step81257⟩, step81258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42538 : Forces 14 118 11 [3,1,0,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c990628f2c518828c2),(834,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step42539 : Forces 14 118 11 [3,1,0,0,9,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step81259 : Forces 14 118 12 [3,1,0,0,9,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step81260 : Forces 14 118 12 [3,1,11,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step81261 : Forces 14 118 12 [3,1,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1b35492a520e4c831439882c518828c2),(477,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step81262 : Forces 14 118 12 [3,1,0,0,9,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step81263 : Forces 14 118 12 [3,1,0,0,9,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step81264 : Forces 14 118 12 [3,1,0,0,9,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42540 : Forces 14 118 11 [3,1,0,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step81259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81260⟩, step81261⟩, True.intro⟩, step81262⟩, True.intro⟩, step81263⟩, True.intro⟩, step81264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22530 : Forces 14 118 10 [3,1,0,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42535⟩, step42536⟩, True.intro⟩, step42537⟩, True.intro⟩, step42538⟩, True.intro⟩, step42539⟩, step42540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42541 : Forces 14 118 11 [3,1,0,0,0,9,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step42542 : Forces 14 118 11 [3,1,10,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step81265 : Forces 14 118 12 [3,1,0,10,0,9,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81266 : Forces 14 118 12 [3,1,11,10,0,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step81267 : Forces 14 118 12 [3,1,0,10,11,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c420c24418820c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step129347 : Forces 14 118 13 [3,1,0,10,0,9,6,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129348 : Forces 14 118 13 [3,1,12,10,0,9,6,11,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step129349 : Forces 14 118 13 [3,1,0,10,12,9,6,11,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x36d9aa48a520528e2c518828c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step129350 : Forces 14 118 13 [3,1,0,10,0,9,6,11,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129351 : Forces 14 118 13 [3,1,0,10,0,9,6,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step81268 : Forces 14 118 12 [3,1,0,10,0,9,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129348⟩, True.intro⟩, step129349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129350⟩, step129351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81269 : Forces 14 118 12 [3,1,0,10,0,9,6,0,8,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692a520e25062239482c518828c2),(666,p 0x1b356a2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step129352 : Forces 14 118 13 [3,1,0,10,0,9,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step129353 : Forces 14 118 13 [3,1,12,10,0,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158821 : Forces 14 118 14 [3,1,0,10,12,9,6,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158822 : Forces 14 118 14 [3,1,13,10,12,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step158823 : Forces 14 118 14 [3,1,0,10,12,9,6,13,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step158824 : Forces 14 118 14 [3,1,0,10,12,9,6,0,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step129354 : Forces 14 118 13 [3,1,0,10,12,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158823⟩, True.intro⟩, step158824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129355 : Forces 14 118 13 [3,1,0,10,0,9,6,12,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129356 : Forces 14 118 13 [3,1,0,10,0,9,6,0,8,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81270 : Forces 14 118 12 [3,1,0,10,0,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step129352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129353⟩, True.intro⟩, step129354⟩, True.intro⟩, True.intro⟩, step129355⟩, True.intro⟩, step129356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42543 : Forces 14 118 11 [3,1,0,10,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81266⟩, True.intro⟩, step81267⟩, True.intro⟩, True.intro⟩, step81268⟩, True.intro⟩, step81269⟩, step81270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81271 : Forces 14 118 12 [3,1,0,0,10,9,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step81272 : Forces 14 118 12 [3,1,11,0,10,9,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step81273 : Forces 14 118 12 [3,1,0,11,10,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c420c24418820c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step81274 : Forces 14 118 12 [3,1,0,0,10,9,6,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step81275 : Forces 14 118 12 [3,1,0,0,10,9,6,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step129357 : Forces 14 118 13 [3,1,0,0,10,9,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step129358 : Forces 14 118 13 [3,1,12,0,10,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158825 : Forces 14 118 14 [3,1,0,12,10,9,6,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158826 : Forces 14 118 14 [3,1,13,12,10,9,6,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step158827 : Forces 14 118 14 [3,1,0,12,10,9,6,13,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step158828 : Forces 14 118 14 [3,1,0,12,10,9,6,0,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step129359 : Forces 14 118 13 [3,1,0,12,10,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158827⟩, True.intro⟩, step158828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129360 : Forces 14 118 13 [3,1,0,0,10,9,6,12,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step129361 : Forces 14 118 13 [3,1,0,0,10,9,6,0,8,12,11,5,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e250610828f2c518820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step81276 : Forces 14 118 12 [3,1,0,0,10,9,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step129357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129358⟩, step129359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129360⟩, True.intro⟩, step129361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42544 : Forces 14 118 11 [3,1,0,0,10,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81272⟩, step81273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81274⟩, True.intro⟩, step81275⟩, step81276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81277 : Forces 14 118 12 [3,1,0,0,0,9,6,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step81278 : Forces 14 118 12 [3,1,11,0,0,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step129362 : Forces 14 118 13 [3,1,0,11,0,9,6,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129363 : Forces 14 118 13 [3,1,12,11,0,9,6,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step129364 : Forces 14 118 13 [3,1,0,11,12,9,6,10,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x36d9aa48a520528e2c518828c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step129365 : Forces 14 118 13 [3,1,0,11,0,9,6,10,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129366 : Forces 14 118 13 [3,1,0,11,0,9,6,10,8,0,12,5,2] [] Required := by
  refine priced 10000 [(667,p 0x365a92294822394824418820c2),(666,p 0x36529229481e314824418820c2),(667,p 0x1529491a29481c318818c2)] ?_
  decide +kernel

theorem step81279 : Forces 14 118 12 [3,1,0,11,0,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129363⟩, True.intro⟩, step129364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129365⟩, step129366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81280 : Forces 14 118 12 [3,1,0,0,11,9,6,10,8,0,0,5,2] [] Required := by
  refine priced 10004 [(179,p 0x1b6cd5246290294714a3113c718830c2),(178,p 0x1b6cd5246290294714a31134618830c2),(179,p 0x1b6cd5245a90294714a31134618830c2),(1071,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step81281 : Forces 14 118 12 [3,1,0,0,0,9,6,10,8,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step81282 : Forces 14 118 12 [3,1,0,0,0,9,6,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42545 : Forces 14 118 11 [3,1,0,0,0,9,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81278⟩, step81279⟩, step81280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81281⟩, step81282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81283 : Forces 14 118 12 [3,1,0,0,0,9,6,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step81284 : Forces 14 118 12 [3,1,11,0,0,9,6,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step81285 : Forces 14 118 12 [3,1,0,11,0,9,6,0,8,10,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81286 : Forces 14 118 12 [3,1,0,0,11,9,6,0,8,10,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step81287 : Forces 14 118 12 [3,1,0,0,0,9,6,11,8,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step81288 : Forces 14 118 12 [3,1,0,0,0,9,6,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step42546 : Forces 14 118 11 [3,1,0,0,0,9,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step81283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81284⟩, step81285⟩, step81286⟩, True.intro⟩, True.intro⟩, step81287⟩, True.intro⟩, True.intro⟩, step81288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42547 : Forces 14 118 11 [3,1,0,0,0,9,6,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step22531 : Forces 14 118 10 [3,1,0,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42542⟩, step42543⟩, step42544⟩, True.intro⟩, True.intro⟩, step42545⟩, True.intro⟩, step42546⟩, step42547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42548 : Forces 14 118 11 [3,1,0,0,0,0,6,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step42549 : Forces 14 118 11 [3,1,10,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x36b94a48a52089e58841842082102),(589,p 0xdae52923cb2c420c2104),(588,p 0x1b54a5247962108),(588,p 0x1754a5247962108),(588,p 0x1754a5246962108)] ?_
  decide +kernel

theorem step81289 : Forces 14 118 12 [3,1,0,10,0,0,6,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step81290 : Forces 14 118 12 [3,1,11,10,0,0,6,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81291 : Forces 14 118 12 [3,1,0,10,11,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x36d9aa48a520528e4c831439882c518828c2),(477,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step81292 : Forces 14 118 12 [3,1,0,10,0,11,6,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step81293 : Forces 14 118 12 [3,1,0,10,0,0,6,9,8,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step129367 : Forces 14 118 13 [3,1,0,10,0,0,6,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129368 : Forces 14 118 13 [3,1,12,10,0,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step158829 : Forces 14 118 14 [3,1,0,10,12,0,6,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158830 : Forces 14 118 14 [3,1,13,10,12,0,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step172731 : Forces 14 118 15 [3,1,0,10,12,13,6,9,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step172732 : Forces 14 118 15 [3,1,14,10,12,13,6,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step172733 : Forces 14 118 15 [3,1,0,10,12,13,6,9,8,14,11,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step158831 : Forces 14 118 14 [3,1,0,10,12,13,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step172731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158832 : Forces 14 118 14 [3,1,0,10,12,0,6,9,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step129369 : Forces 14 118 13 [3,1,0,10,12,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158830⟩, True.intro⟩, True.intro⟩, step158831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129370 : Forces 14 118 13 [3,1,0,10,0,12,6,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step129371 : Forces 14 118 13 [3,1,0,10,0,0,6,9,8,12,11,5,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step81294 : Forces 14 118 12 [3,1,0,10,0,0,6,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step129367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129368⟩, True.intro⟩, step129369⟩, step129370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42550 : Forces 14 118 11 [3,1,0,10,0,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step81289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81290⟩, True.intro⟩, step81291⟩, step81292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81293⟩, step81294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42551 : Forces 14 118 11 [3,1,0,0,10,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x6db354914a40a51c990628f2c518828c2),(834,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step42552 : Forces 14 118 11 [3,1,0,0,0,10,6,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x36d96a48a520528e44f24418820c2),(666,p 0x1b64a52452903cd24418820c2),(667,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step42553 : Forces 14 118 11 [3,1,0,0,0,0,6,9,8,10,0,5,2] [] Required := by
  refine priced 10000 [(376,p 0x366ad4356916b41344f2c518828c2),(422,p 0x1b356a18b49344f2c518828c2),(94,p 0x1b356a16b4913cd24418820c2),(235,p 0xd98b5113cb24418820c2),(141,p 0xd96b5113c91c318818c2),(47,p 0x1ab58f3491c318818c2),(93,p 0x1ab58f2c91c318818c2),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step42554 : Forces 14 118 11 [3,1,0,0,0,0,6,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22532 : Forces 14 118 10 [3,1,0,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42549⟩, step42550⟩, step42551⟩, step42552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42553⟩, step42554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22533 : Forces 14 118 10 [3,1,0,0,0,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

end Pure14L118
