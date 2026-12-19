import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11378 : Forces 14 118 9 [1,0,0,0,0,7,4,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39558 : Forces 14 118 11 [1,8,0,0,0,7,4,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step123266 : Forces 14 118 13 [1,8,10,0,0,7,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step155864 : Forces 14 118 14 [1,8,10,12,0,7,4,0,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155865 : Forces 14 118 14 [1,8,10,12,13,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b6cd524a948389418420a),(715,p 0xdb252924c941c420c)] ?_
  decide +kernel

theorem step155866 : Forces 14 118 14 [1,8,10,12,0,7,4,13,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step155867 : Forces 14 118 14 [1,8,10,12,0,7,4,0,6,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step155868 : Forces 14 118 14 [1,8,10,12,0,7,4,0,6,0,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step123267 : Forces 14 118 13 [1,8,10,12,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step155864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155865⟩, True.intro⟩, True.intro⟩, step155866⟩, True.intro⟩, step155867⟩, step155868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123268 : Forces 14 118 13 [1,8,10,0,12,7,4,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step123269 : Forces 14 118 13 [1,8,10,0,0,7,4,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step123270 : Forces 14 118 13 [1,8,10,0,0,7,4,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step155869 : Forces 14 118 14 [1,8,10,0,0,7,4,0,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step171383 : Forces 14 118 15 [1,8,10,13,0,7,4,0,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step184291 : Forces 14 118 17 [1,8,10,13,14,7,4,0,6,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184292 : Forces 14 118 17 [1,8,10,13,14,7,4,16,6,0,12,3,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step184293 : Forces 14 118 17 [1,8,10,13,14,7,4,0,6,16,12,3,2] [] Required := by
  refine collision 1 4 9 12 31 ?_
  decide +kernel

theorem step179641 : Forces 14 118 16 [1,8,10,13,14,7,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step184291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184292⟩, True.intro⟩, step184293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171384 : Forces 14 118 15 [1,8,10,13,14,7,4,0,6,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179641
  decide +kernel

theorem step171385 : Forces 14 118 15 [1,8,10,13,0,7,4,14,6,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171386 : Forces 14 118 15 [1,8,10,13,0,7,4,0,6,14,12,3,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step155870 : Forces 14 118 14 [1,8,10,13,0,7,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step171383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171384⟩, True.intro⟩, True.intro⟩, step171385⟩, True.intro⟩, step171386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171387 : Forces 14 118 15 [1,8,10,0,13,7,4,0,6,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step171388 : Forces 14 118 15 [1,8,10,14,13,7,4,0,6,0,12,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step171389 : Forces 14 118 15 [1,8,10,0,13,7,4,14,6,0,12,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step171390 : Forces 14 118 15 [1,8,10,0,13,7,4,0,6,14,12,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step155871 : Forces 14 118 14 [1,8,10,0,13,7,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step171387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171389⟩, True.intro⟩, step171390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155872 : Forces 14 118 14 [1,8,10,0,0,7,4,13,6,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155873 : Forces 14 118 14 [1,8,10,0,0,7,4,0,6,13,12,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step123271 : Forces 14 118 13 [1,8,10,0,0,7,4,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step155869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155870⟩, step155871⟩, True.intro⟩, True.intro⟩, step155872⟩, True.intro⟩, step155873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75623 : Forces 14 118 12 [1,8,10,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123267⟩, step123268⟩, True.intro⟩, True.intro⟩, step123269⟩, True.intro⟩, step123270⟩, step123271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39559 : Forces 14 118 11 [1,8,10,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75623
  decide +kernel

theorem step123272 : Forces 14 118 13 [1,8,0,10,0,7,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155874 : Forces 14 118 14 [1,8,12,10,0,7,4,0,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155875 : Forces 14 118 14 [1,8,12,10,13,7,4,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step155876 : Forces 14 118 14 [1,8,12,10,0,7,4,13,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step155877 : Forces 14 118 14 [1,8,12,10,0,7,4,0,6,13,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step155878 : Forces 14 118 14 [1,8,12,10,0,7,4,0,6,0,13,3,2] [] Required := by
  refine priced 9998 [(769,p 0x36629254941c4a0c3c72902946),(385,p 0x365a924c941c4a0c3c72902946),(384,p 0x192949264a0e25061e3148)] ?_
  decide +kernel

theorem step123273 : Forces 14 118 13 [1,8,12,10,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step155874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155875⟩, True.intro⟩, True.intro⟩, step155876⟩, True.intro⟩, step155877⟩, step155878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123274 : Forces 14 118 13 [1,8,0,10,12,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x36d9aa495290712830941442083c618830c2),(2,p 0x1b6cd524a928389418420a2c418820c2),(1,p 0x1b6cb5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step123275 : Forces 14 118 13 [1,8,0,10,0,7,4,12,6,0,0,3,2] [] Required := by
  refine priced 9998 [(66,p 0x36d9aa48a520528e29462641483c618830c2),(662,p 0xdb65a92294822394824418820c2),(729,p 0xdb6529229481e314824418820c2),(132,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step123276 : Forces 14 118 13 [1,8,0,10,0,7,4,0,6,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250622394834418820c2)] ?_
  decide +kernel

theorem step123277 : Forces 14 118 13 [1,8,0,10,0,7,4,0,6,0,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step75624 : Forces 14 118 12 [1,8,0,10,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123273⟩, True.intro⟩, step123274⟩, True.intro⟩, True.intro⟩, step123275⟩, True.intro⟩, step123276⟩, step123277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39560 : Forces 14 118 11 [1,8,0,10,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75624
  decide +kernel

theorem step39561 : Forces 14 118 11 [1,8,0,0,10,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x6db35492a520e250612828f3c518828c2),(476,p 0x6db35492a4a0e250610828f2c418820c2),(477,p 0x1b54a52499083891c318818c2)] ?_
  decide +kernel

theorem step39562 : Forces 14 118 11 [1,8,0,0,0,7,4,10,6,0,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0x36d9aa48a520528e44f24418820c2),(555,p 0x36d94a48a520528e44d24418820c2),(278,p 0x1b6ca52452903cd24418820c2),(833,p 0xdaa52923cb24318818c2)] ?_
  decide +kernel

theorem step39563 : Forces 14 118 11 [1,8,0,0,0,7,4,0,6,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c44f34418820c2)] ?_
  decide +kernel

theorem step39564 : Forces 14 118 11 [1,8,0,0,0,7,4,0,6,0,10,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x366a9254941c4a0c3cf2c418820c2),(526,p 0x294a26420e3491c318818c2),(1053,p 0x842059218c6)] ?_
  decide +kernel

theorem step21268 : Forces 14 118 10 [1,8,0,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step39558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39559⟩, step39560⟩, step39561⟩, True.intro⟩, True.intro⟩, step39562⟩, True.intro⟩, step39563⟩, step39564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11379 : Forces 14 118 9 [1,8,0,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21268
  decide +kernel

theorem step21269 : Forces 14 118 10 [1,0,8,0,0,7,4,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step123278 : Forces 14 118 13 [1,9,8,0,0,7,4,0,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step155879 : Forces 14 118 14 [1,9,8,12,0,7,4,0,6,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155880 : Forces 14 118 14 [1,9,8,12,13,7,4,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step155881 : Forces 14 118 14 [1,9,8,12,0,7,4,13,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155882 : Forces 14 118 14 [1,9,8,12,0,7,4,0,6,13,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step155883 : Forces 14 118 14 [1,9,8,12,0,7,4,0,6,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step123279 : Forces 14 118 13 [1,9,8,12,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step155879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155880⟩, True.intro⟩, True.intro⟩, step155881⟩, True.intro⟩, step155882⟩, step155883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123280 : Forces 14 118 13 [1,9,8,0,12,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa495290712830941478e41852082902),(476,p 0x36d9aa495250712830841478a41842082102),(477,p 0xdaa52924c841c2108)] ?_
  decide +kernel

theorem step123281 : Forces 14 118 13 [1,9,8,0,0,7,4,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step123282 : Forces 14 118 13 [1,9,8,0,0,7,4,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step123283 : Forces 14 118 13 [1,9,8,0,0,7,4,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75625 : Forces 14 118 12 [1,9,8,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step123278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123279⟩, step123280⟩, True.intro⟩, True.intro⟩, step123281⟩, True.intro⟩, step123282⟩, step123283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39565 : Forces 14 118 11 [1,9,8,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step75625
  decide +kernel

theorem step21270 : Forces 14 118 10 [1,9,8,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39565
  decide +kernel

theorem step21271 : Forces 14 118 10 [1,0,8,9,0,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6db35492a520e250622394818a3122082),(230,p 0x6db31492a520e250622394818a3122082),(230,p 0x6db31492a4a0e25061e394818a3122082),(115,p 0x6db3149264a0e25061e394818a3122082),(229,p 0x36d94a493250712830f18a4122082),(230,p 0x36b94a493250710830f14a4122082),(862,p 0xa1082)] ?_
  decide +kernel

theorem step21272 : Forces 14 118 10 [1,0,8,0,9,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21273 : Forces 14 118 10 [1,0,8,0,0,7,4,9,6,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21274 : Forces 14 118 10 [1,0,8,0,0,7,4,0,6,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21275 : Forces 14 118 10 [1,0,8,0,0,7,4,0,6,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11380 : Forces 14 118 9 [1,0,8,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step21269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21270⟩, True.intro⟩, step21271⟩, step21272⟩, True.intro⟩, True.intro⟩, step21273⟩, True.intro⟩, step21274⟩, step21275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11381 : Forces 14 118 9 [1,0,0,8,0,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11382 : Forces 14 118 9 [1,0,0,0,8,7,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(388,p 0xdb66a9254a41c520c25051e7962882),(116,p 0xdb66a9254941c4a0c25051e7962882),(387,p 0xdb66a9254941c4a0c25051e6922082),(156,p 0x6d5294926420e21061238e1882),(310,p 0x36529421081238a1082),(271,p 0xb94a50842038a1082),(310,p 0x5ca52838a1082),(620,p 0xa1082)] ?_
  decide +kernel

theorem step11383 : Forces 14 118 9 [1,0,0,0,0,7,4,8,6,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db354914a40a51c89e5962882),(357,p 0x1b64a5247964922082),(358,p 0x1b64a52479648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11384 : Forces 14 118 9 [1,0,0,0,0,7,4,0,6,8,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11385 : Forces 14 118 9 [1,0,0,0,0,7,4,0,6,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4815 : Forces 14 118 8 [1,0,0,0,0,7,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step11378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11379⟩, step11380⟩, step11381⟩, step11382⟩, True.intro⟩, True.intro⟩, step11383⟩, True.intro⟩, step11384⟩, step11385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4816 : Forces 14 118 8 [1,0,0,0,0,0,4,7,6,0,0,3,2] [] Required := by
  refine priced 10002 [(58,p 0x1b6cd5246a9035472aaa689e3882),(410,p 0x1b6cd5246a9035472a9a26962882),(731,p 0x6d529492269648e1882),(263,p 0x6d529491e59248e1882),(994,p 0x59238a1082),(29,p 0x10840a1082)] ?_
  decide +kernel

theorem step4817 : Forces 14 118 8 [1,0,0,0,0,0,4,0,6,7,0,3,2] [] Required := by
  refine priced 10002 [(283,p 0x1b356a1ab49729072a89e6962882),(377,p 0x1b356a1ab49729072689e6962882),(283,p 0x1b356a1ab49529072689e5922082),(95,p 0x1b356a1ab4952507227964922082),(47,p 0x3c529438a1082)] ?_
  decide +kernel

theorem step4818 : Forces 14 118 8 [1,0,0,0,0,0,4,0,6,0,7,3,2] [] Required := by
  refine priced 10003 [(455,p 0xd9aa49529072689e5962882),(454,p 0xd9aa49525072679a5922082),(455,p 0xb94a49325071e79648e1882),(909,p 0x21081a59238a1082)] ?_
  decide +kernel

theorem step4819 : Forces 14 118 8 [1,0,0,0,0,0,4,0,0,6,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d729072689e6962882),(2,p 0x366ad455525072279a4922082),(2,p 0x6ad64d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
