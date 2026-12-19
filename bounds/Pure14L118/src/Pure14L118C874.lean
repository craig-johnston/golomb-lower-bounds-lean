import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11320 : Forces 14 118 9 [1,0,7,0,0,6,4,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f1883162882),(2,p 0x1b6d554941c420c3cd1083122082),(2,p 0x36aa6990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75431 : Forces 14 118 12 [1,8,7,0,0,6,4,0,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step75432 : Forces 14 118 12 [1,8,7,11,0,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6aa64a0e21061e3148),(1,p 0xdaeaa64a0e21061e3148),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step75433 : Forces 14 118 12 [1,8,7,0,11,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(278,p 0x6db6d5290714830941488e41872083902),(1389,p 0xdaaaa6420e2106162106),(1111,p 0x6d54c84202108)] ?_
  decide +kernel

theorem step75434 : Forces 14 118 12 [1,8,7,0,0,6,4,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step123048 : Forces 14 118 13 [1,8,7,0,0,6,4,0,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step123049 : Forces 14 118 13 [1,8,7,12,0,6,4,0,11,0,0,3,2] [] Required := by
  refine priced 9997 [(175,p 0x36d9aa495290714831320a40e51872883942),(527,p 0x6db2949264a0e21061e3148),(1052,p 0x6d92949264a0e21061e2948)] ?_
  decide +kernel

theorem step123050 : Forces 14 118 13 [1,8,7,0,12,6,4,0,11,0,0,3,2] [] Required := by
  refine priced 10003 [(370,p 0x36d9aa495290714830941478e41852082902),(371,p 0x36d9aa495290712830941478e41852082902),(1111,p 0xdaa529244841c2108)] ?_
  decide +kernel

theorem step123051 : Forces 14 118 13 [1,8,7,0,0,6,4,12,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155691 : Forces 14 118 14 [1,8,7,0,0,6,4,0,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155692 : Forces 14 118 14 [1,8,7,13,0,6,4,0,11,12,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x1b356a1ab49529071283111ca40e51852882942),(1250,p 0x1b316a264a0e21061e2948)] ?_
  decide +kernel

theorem step155693 : Forces 14 118 14 [1,8,7,0,13,6,4,0,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155694 : Forces 14 118 14 [1,8,7,0,0,6,4,13,11,12,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step155695 : Forces 14 118 14 [1,8,7,0,0,6,4,0,11,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123052 : Forces 14 118 13 [1,8,7,0,0,6,4,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step155691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155692⟩, step155693⟩, True.intro⟩, True.intro⟩, step155694⟩, True.intro⟩, True.intro⟩, step155695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123053 : Forces 14 118 13 [1,8,7,0,0,6,4,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75435 : Forces 14 118 12 [1,8,7,0,0,6,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123049⟩, step123050⟩, True.intro⟩, True.intro⟩, step123051⟩, True.intro⟩, step123052⟩, step123053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123054 : Forces 14 118 13 [1,8,7,0,0,6,4,0,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step123055 : Forces 14 118 13 [1,8,7,12,0,6,4,0,0,11,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x366ad46d529071483111ca40e51862883142),(222,p 0xd9ab51554941c420c3c62902946),(889,p 0x6cd5a8aaa4a0e21061e3148),(223,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step123056 : Forces 14 118 13 [1,8,7,0,12,6,4,0,0,11,0,3,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46d5290712830841478e41852082902),(833,p 0xd5acaa2420e2106122106)] ?_
  decide +kernel

theorem step123057 : Forces 14 118 13 [1,8,7,0,0,6,4,12,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155696 : Forces 14 118 14 [1,8,7,0,0,6,4,0,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step155697 : Forces 14 118 14 [1,8,7,13,0,6,4,0,12,11,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x1b356a1ab49529071283111ca40e51852882942),(1250,p 0x1b316a264a0e21061e2948)] ?_
  decide +kernel

theorem step155698 : Forces 14 118 14 [1,8,7,0,13,6,4,0,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155699 : Forces 14 118 14 [1,8,7,0,0,6,4,13,12,11,0,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step155700 : Forces 14 118 14 [1,8,7,0,0,6,4,0,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step123058 : Forces 14 118 13 [1,8,7,0,0,6,4,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155697⟩, step155698⟩, True.intro⟩, True.intro⟩, step155699⟩, True.intro⟩, True.intro⟩, step155700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123059 : Forces 14 118 13 [1,8,7,0,0,6,4,0,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75436 : Forces 14 118 12 [1,8,7,0,0,6,4,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123055⟩, step123056⟩, True.intro⟩, True.intro⟩, step123057⟩, step123058⟩, True.intro⟩, step123059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75437 : Forces 14 118 12 [1,8,7,0,0,6,4,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39494 : Forces 14 118 11 [1,8,7,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75432⟩, step75433⟩, True.intro⟩, True.intro⟩, step75434⟩, step75435⟩, step75436⟩, step75437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21224 : Forces 14 118 10 [1,8,7,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step39494
  decide +kernel

theorem step11321 : Forces 14 118 9 [1,8,7,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21224
  decide +kernel

theorem step11322 : Forces 14 118 9 [1,0,7,8,0,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0xdb6daa520e25062239481ca3162882),(357,p 0xdb6baa4a0e25061e394818a3122082),(893,p 0x6db555250710830f18a4122082),(89,p 0x6d5553250710830d14a4122082),(89,p 0xdaaa90840d14a4122082)] ?_
  decide +kernel

theorem step11323 : Forces 14 118 9 [1,0,7,0,8,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step11324 : Forces 14 118 9 [1,0,7,0,0,6,4,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step21225 : Forces 14 118 10 [1,0,7,0,0,6,4,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21226 : Forces 14 118 10 [1,9,7,0,0,6,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step21227 : Forces 14 118 10 [1,0,7,9,0,6,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x6db35492a520e250622394818a3122082),(230,p 0x6db31492a520e250622394818a3122082),(230,p 0x6db31492a4a0e25061e394818a3122082),(115,p 0x6db3149264a0e25061e394818a3122082),(229,p 0x36d94a493250712830f18a4122082),(230,p 0x36b94a493250710830f14a4122082),(862,p 0xa1082)] ?_
  decide +kernel

theorem step21228 : Forces 14 118 10 [1,0,7,0,9,6,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21229 : Forces 14 118 10 [1,0,7,0,0,6,4,9,8,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step21230 : Forces 14 118 10 [1,0,7,0,0,6,4,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step21231 : Forces 14 118 10 [1,0,7,0,0,6,4,0,8,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11325 : Forces 14 118 9 [1,0,7,0,0,6,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step21225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21226⟩, True.intro⟩, step21227⟩, step21228⟩, True.intro⟩, True.intro⟩, step21229⟩, True.intro⟩, step21230⟩, step21231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11326 : Forces 14 118 9 [1,0,7,0,0,6,4,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(238,p 0xd9ab51b54a41c520c44f1c83162882),(119,p 0xd9ab51b54a41c520c44f1883122082),(357,p 0xd9ab51b54a41c4a0c44f1883122082),(357,p 0xd9ab51554941c420c3cd1083122082),(358,p 0xd96b51544841c420c3c910830e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11327 : Forces 14 118 9 [1,0,7,0,0,6,4,0,0,0,8,3,2] [] Required := by
  refine priced 10000 [(755,p 0x6db54941c4a0c44f1883122082),(377,p 0x6d554941c420c3cd1083122082),(283,p 0x2a9a6420e34910830e1882),(94,p 0xaa6990838d10840e1882),(283,p 0x2a990840d10840e1882),(283,p 0x55321080a1082)] ?_
  decide +kernel

theorem step4794 : Forces 14 118 8 [1,0,7,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11321⟩, True.intro⟩, step11322⟩, step11323⟩, True.intro⟩, True.intro⟩, step11324⟩, step11325⟩, step11326⟩, step11327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4795 : Forces 14 118 8 [1,0,0,7,0,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(51,p 0x1b6db54a41c520c4c829079a3082),(102,p 0x1b6d954941c4a0c4472906922082),(26,p 0x1b6d954941c4a0c4472905922082),(510,p 0x1b6d954941c4a0c3c72905922082),(229,p 0x1b6d754941c4a0c3c72905922082),(102,p 0x1b6d554941c4a0c3c72905922082),(128,p 0x1b6d554941c4a0c3c72904922082),(51,p 0x1b6d554941c420c3c62904922082),(128,p 0x1b65554941c420c3c62904922082),(102,p 0x1b6554c941c420c3c62904922082)] ?_
  decide +kernel

theorem step4796 : Forces 14 118 8 [1,0,0,0,7,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(288,p 0x1b6db54a41c520c25052279a3082),(168,p 0x1b6db54a41c520c25051e6962882),(288,p 0x1b6db54941c4a0c25051e6962882),(7,p 0x1b6d54c841c420c21051a48e1882),(204,p 0x1b6d54c841c420c21051a38e1882),(7,p 0x6db55121071a38e1882),(997,p 0x6554c842038a1082),(35,p 0x14a50842038a1082),(267,p 0x294a0a1082)] ?_
  decide +kernel

theorem step4797 : Forces 14 118 8 [1,0,0,0,0,6,4,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(230,p 0x1b6db35281a938d498aa68a24082),(804,p 0xdb6a94940949c79a4922082),(345,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step11328 : Forces 14 118 9 [1,0,0,0,0,6,4,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75438 : Forces 14 118 12 [1,8,0,0,0,6,4,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step123060 : Forces 14 118 13 [1,8,11,0,0,6,4,0,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step155701 : Forces 14 118 14 [1,8,11,12,0,6,4,0,7,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155702 : Forces 14 118 14 [1,8,11,12,13,6,4,0,7,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155703 : Forces 14 118 14 [1,8,11,12,0,6,4,13,7,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step155704 : Forces 14 118 14 [1,8,11,12,0,6,4,0,7,13,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step171280 : Forces 14 118 15 [1,8,11,12,0,6,4,0,7,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step171281 : Forces 14 118 15 [1,8,11,12,14,6,4,0,7,0,13,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step171282 : Forces 14 118 15 [1,8,11,12,0,6,4,14,7,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step171283 : Forces 14 118 15 [1,8,11,12,0,6,4,0,7,14,13,3,2] [] Required := by
  refine collision 0 4 9 13 32 ?_
  decide +kernel

theorem step155705 : Forces 14 118 14 [1,8,11,12,0,6,4,0,7,0,13,3,2] [] Required := by
  refine splitGap ?_ step171280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171281⟩, True.intro⟩, True.intro⟩, step171282⟩, True.intro⟩, step171283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123061 : Forces 14 118 13 [1,8,11,12,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step155701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155702⟩, True.intro⟩, True.intro⟩, step155703⟩, True.intro⟩, step155704⟩, step155705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123062 : Forces 14 118 13 [1,8,11,0,12,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x36d9aa495290712830941478e41852082902),(476,p 0x36d9aa495250712830841478a41842082102),(477,p 0xdaa52924c841c2108)] ?_
  decide +kernel

theorem step123063 : Forces 14 118 13 [1,8,11,0,0,6,4,12,7,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step123064 : Forces 14 118 13 [1,8,11,0,0,6,4,0,7,12,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step155706 : Forces 14 118 14 [1,8,11,0,0,6,4,0,7,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step171284 : Forces 14 118 15 [1,8,11,13,0,6,4,0,7,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step171285 : Forces 14 118 15 [1,8,11,13,14,6,4,0,7,0,12,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step171286 : Forces 14 118 15 [1,8,11,13,0,6,4,14,7,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step171287 : Forces 14 118 15 [1,8,11,13,0,6,4,0,7,14,12,3,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step155707 : Forces 14 118 14 [1,8,11,13,0,6,4,0,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step171284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171285⟩, True.intro⟩, True.intro⟩, step171286⟩, True.intro⟩, step171287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155708 : Forces 14 118 14 [1,8,11,0,13,6,4,0,7,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step155709 : Forces 14 118 14 [1,8,11,0,0,6,4,13,7,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155710 : Forces 14 118 14 [1,8,11,0,0,6,4,0,7,13,12,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step123065 : Forces 14 118 13 [1,8,11,0,0,6,4,0,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step155706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155707⟩, step155708⟩, True.intro⟩, True.intro⟩, step155709⟩, True.intro⟩, step155710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75439 : Forces 14 118 12 [1,8,11,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step123060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123061⟩, step123062⟩, True.intro⟩, True.intro⟩, step123063⟩, True.intro⟩, step123064⟩, step123065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123066 : Forces 14 118 13 [1,8,0,11,0,6,4,0,7,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155711 : Forces 14 118 14 [1,8,12,11,0,6,4,0,7,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155712 : Forces 14 118 14 [1,8,12,11,13,6,4,0,7,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155713 : Forces 14 118 14 [1,8,12,11,0,6,4,13,7,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step155714 : Forces 14 118 14 [1,8,12,11,0,6,4,0,7,13,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step155715 : Forces 14 118 14 [1,8,12,11,0,6,4,0,7,0,13,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e3948)] ?_
  decide +kernel

theorem step123067 : Forces 14 118 13 [1,8,12,11,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step155711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155712⟩, True.intro⟩, True.intro⟩, step155713⟩, True.intro⟩, step155714⟩, step155715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123068 : Forces 14 118 13 [1,8,0,11,12,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x36d9aa495290712830941442083c618830c2),(2,p 0x1b6cd524a928389418420a2c418820c2),(1,p 0x1b6cb5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step123069 : Forces 14 118 13 [1,8,0,11,0,6,4,12,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b6ca524529029472239482c418820c2),(1,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step123070 : Forces 14 118 13 [1,8,0,11,0,6,4,0,7,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e250622394834418820c2)] ?_
  decide +kernel

theorem step123071 : Forces 14 118 13 [1,8,0,11,0,6,4,0,7,0,12,3,2] [] Required := by
  refine priced 10003 [(270,p 0x1b35492a4a0e25061e39482c418820c2),(271,p 0x1b3549264a0e25061e394824418820c2),(1081,p 0x1b2949264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step75440 : Forces 14 118 12 [1,8,0,11,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step123066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123067⟩, True.intro⟩, step123068⟩, True.intro⟩, True.intro⟩, step123069⟩, True.intro⟩, step123070⟩, step123071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75441 : Forces 14 118 12 [1,8,0,0,11,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x6db35492a520e250612828f3c518828c2),(238,p 0x6db35492a520e250610828f2c418820c2),(238,p 0x6db35492a4a0e250610828f2c418820c2),(238,p 0x1b54a52499083891c318818c2),(239,p 0x6ca52889083891c318818c2)] ?_
  decide +kernel

theorem step75442 : Forces 14 118 12 [1,8,0,0,0,6,4,11,7,0,0,3,2] [] Required := by
  refine priced 10004 [(152,p 0x6db354916a40a51c528c4d13c618828c2),(303,p 0x36d96a48a520528e44f24418820c2),(757,p 0x1b6ca52452903cd24418820c2),(606,p 0xdaa52923c91c318818c2)] ?_
  decide +kernel

theorem step75443 : Forces 14 118 12 [1,8,0,0,0,6,4,0,7,11,0,3,2] [] Required := by
  refine priced 10000 [(278,p 0x6cd5a86ad254a41c4a0c44f3c518828c2),(833,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step75444 : Forces 14 118 12 [1,8,0,0,0,6,4,0,7,0,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c44f2c418820c2),(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step39495 : Forces 14 118 11 [1,8,0,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step75438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75439⟩, step75440⟩, step75441⟩, True.intro⟩, True.intro⟩, step75442⟩, True.intro⟩, step75443⟩, step75444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21232 : Forces 14 118 10 [1,8,0,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step39495
  decide +kernel

theorem step11329 : Forces 14 118 9 [1,8,0,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21232
  decide +kernel

theorem step11330 : Forces 14 118 9 [1,0,8,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(49,p 0xdb66a9254a41c520c4cf1c831a3082),(441,p 0xdb66a9254a41c4a0c44f1883122082),(343,p 0xdb66a9254941c4a0c44f1883122082),(294,p 0xdb652924c941c4a0c3cd1083122082),(246,p 0xdaa52924c841c420c3c910830e1882),(1029,p 0xa1082)] ?_
  decide +kernel

theorem step11331 : Forces 14 118 9 [1,0,0,8,0,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step11332 : Forces 14 118 9 [1,0,0,0,8,6,4,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(388,p 0xdb66a9254a41c520c25051e7962882),(116,p 0xdb66a9254941c4a0c25051e7962882),(387,p 0xdb66a9254941c4a0c25051e6922082),(156,p 0x6d5294926420e21061238e1882),(310,p 0x36529421081238a1082),(271,p 0xb94a50842038a1082),(310,p 0x5ca52838a1082),(620,p 0xa1082)] ?_
  decide +kernel

theorem step11333 : Forces 14 118 9 [1,0,0,0,0,6,4,8,7,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db354914a40a51c89e5962882),(357,p 0x1b64a5247964922082),(358,p 0x1b64a52479648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11334 : Forces 14 118 9 [1,0,0,0,0,6,4,0,7,8,0,3,2] [] Required := by
  refine priced 9998 [(172,p 0xd9ab50d5a4b94838a41899e6962882),(518,p 0xd9ab50d5a4b94838941889e6962882),(172,p 0xd9ab50d5a4a94838941889e6922082),(172,p 0xd9ab50d5a4a9283894187964922082),(1207,p 0xa1082)] ?_
  decide +kernel

theorem step11335 : Forces 14 118 9 [1,0,0,0,0,6,4,0,7,0,8,3,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd524992838941879e6922082),(1111,p 0x6ca524992838941879a48e1882),(555,p 0x1238a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step4798 : Forces 14 118 8 [1,0,0,0,0,6,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11329⟩, step11330⟩, step11331⟩, step11332⟩, True.intro⟩, True.intro⟩, step11333⟩, True.intro⟩, step11334⟩, step11335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4799 : Forces 14 118 8 [1,0,0,0,0,6,4,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x1b356a36a94838941889e6922082),(556,p 0x1b356a32a94838941889e6922082),(93,p 0x1b356a2aa92838841879a4922082),(92,p 0x1b356a2a990838841879a4922082),(185,p 0x1b356a2a990838841879648e1882),(741,p 0x38a1082)] ?_
  decide +kernel

theorem step4800 : Forces 14 118 8 [1,0,0,0,0,6,4,0,0,0,7,3,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step4801 : Forces 14 118 8 [1,0,0,0,0,0,4,6,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5029272689e6962882),(2,p 0x36daa525025272279a4922082),(2,p 0x1b55325281e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
