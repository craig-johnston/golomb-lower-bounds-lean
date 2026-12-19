import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11045 : Forces 14 118 9 [1,0,6,0,0,4,7,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f1883162882),(2,p 0x1b6d554941c420c3cd1083122082),(2,p 0x36aa6990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38703 : Forces 14 118 11 [1,8,6,0,0,4,7,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e25062278c41852082902),(2,p 0xdb6aaa4a0e21061e68841842082102),(2,p 0x6d54d321071a2108)] ?_
  decide +kernel

theorem step38704 : Forces 14 118 11 [1,8,6,10,0,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2aa6420e21061e3148),(1,p 0xdaaaa6420e21061a2948),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step38705 : Forces 14 118 11 [1,8,6,0,10,4,7,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38706 : Forces 14 118 11 [1,8,6,0,0,4,7,10,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step121014 : Forces 14 118 13 [1,8,6,0,0,4,7,0,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step121015 : Forces 14 118 13 [1,8,6,12,0,4,7,0,10,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a508420294a)] ?_
  decide +kernel

theorem step121016 : Forces 14 118 13 [1,8,6,0,12,4,7,0,10,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step121017 : Forces 14 118 13 [1,8,6,0,0,4,7,12,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5247922106)] ?_
  decide +kernel

theorem step154583 : Forces 14 118 14 [1,8,6,0,0,4,7,0,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154584 : Forces 14 118 14 [1,8,6,13,0,4,7,0,10,12,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x1b356a1ab49529071483111ca40e51862883142),(2083,p 0x6ad644841c314a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step154585 : Forces 14 118 14 [1,8,6,0,13,4,7,0,10,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step154586 : Forces 14 118 14 [1,8,6,0,0,4,7,13,10,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e68841842082102),(1,p 0xd5ac7922106),(1,p 0x162108)] ?_
  decide +kernel

theorem step154587 : Forces 14 118 14 [1,8,6,0,0,4,7,0,10,12,13,3,2] [] Required := by
  refine priced 8 [(1,p 0x26420e21061e58841842082102),(1,p 0x4c841c6922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step121018 : Forces 14 118 13 [1,8,6,0,0,4,7,0,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step154583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154584⟩, step154585⟩, True.intro⟩, True.intro⟩, step154586⟩, True.intro⟩, True.intro⟩, step154587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121019 : Forces 14 118 13 [1,8,6,0,0,4,7,0,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step73612 : Forces 14 118 12 [1,8,6,0,0,4,7,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121015⟩, step121016⟩, True.intro⟩, True.intro⟩, step121017⟩, True.intro⟩, step121018⟩, step121019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38707 : Forces 14 118 11 [1,8,6,0,0,4,7,0,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step73612
  decide +kernel

theorem step121020 : Forces 14 118 13 [1,8,6,0,0,4,7,0,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step121021 : Forces 14 118 13 [1,8,6,12,0,4,7,0,0,10,0,3,2] [] Required := by
  refine priced 5001 [(22,p 0x366ad46d5290714831320a41051872883942),(89,p 0x366ad46d525071283111ca40e51862883142),(667,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step121022 : Forces 14 118 13 [1,8,6,0,12,4,7,0,0,10,0,3,2] [] Required := by
  refine priced 9997 [(571,p 0x366ad46d5290712830841478e41862083102),(572,p 0x1ab59344841c2108),(857,p 0x6ad64c84202108),(571,p 0x5ad64c84202108),(2286,p 0x264210)] ?_
  decide +kernel

theorem step121023 : Forces 14 118 13 [1,8,6,0,0,4,7,12,0,10,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad454a4a04a4e25262268a41842082102),(666,p 0x1b356a2a525025271e68841842082102),(667,p 0x6ad65494a07922106)] ?_
  decide +kernel

theorem step154588 : Forces 14 118 14 [1,8,6,0,0,4,7,0,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154589 : Forces 14 118 14 [1,8,6,13,0,4,7,0,12,10,0,3,2] [] Required := by
  refine priced 10004 [(417,p 0x1b356a1ab49529071483111ca40e51862883142),(2083,p 0x6ad644841c314a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step154590 : Forces 14 118 14 [1,8,6,0,13,4,7,0,12,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step154591 : Forces 14 118 14 [1,8,6,0,0,4,7,13,12,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1e68841842082102),(1,p 0xd5ac7922106),(1,p 0x162108)] ?_
  decide +kernel

theorem step154592 : Forces 14 118 14 [1,8,6,0,0,4,7,0,12,10,13,3,2] [] Required := by
  refine priced 8 [(1,p 0x26420e21061e58841842082102),(1,p 0x4c841c6922106),(1,p 0x21081a2108)] ?_
  decide +kernel

theorem step121024 : Forces 14 118 13 [1,8,6,0,0,4,7,0,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step154588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154589⟩, step154590⟩, True.intro⟩, True.intro⟩, step154591⟩, True.intro⟩, True.intro⟩, step154592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121025 : Forces 14 118 13 [1,8,6,0,0,4,7,0,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step73613 : Forces 14 118 12 [1,8,6,0,0,4,7,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step121020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121021⟩, step121022⟩, True.intro⟩, True.intro⟩, step121023⟩, step121024⟩, True.intro⟩, step121025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38708 : Forces 14 118 11 [1,8,6,0,0,4,7,0,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step73613
  decide +kernel

theorem step38709 : Forces 14 118 11 [1,8,6,0,0,4,7,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20776 : Forces 14 118 10 [1,8,6,0,0,4,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38704⟩, step38705⟩, True.intro⟩, True.intro⟩, step38706⟩, step38707⟩, step38708⟩, step38709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11046 : Forces 14 118 9 [1,8,6,0,0,4,7,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20776
  decide +kernel

theorem step11047 : Forces 14 118 9 [1,0,6,8,0,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0xdb6daa520e25062239481ca3162882),(357,p 0xdb6baa4a0e25061e394818a3122082),(893,p 0x6db555250710830f18a4122082),(89,p 0x6d5553250710830d14a4122082),(89,p 0xdaaa90840d14a4122082)] ?_
  decide +kernel

theorem step11048 : Forces 14 118 9 [1,0,6,0,8,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step11049 : Forces 14 118 9 [1,0,6,0,0,4,7,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step20777 : Forces 14 118 10 [1,0,6,0,0,4,7,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step121026 : Forces 14 118 13 [1,9,6,0,0,4,7,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step121027 : Forces 14 118 13 [1,9,6,12,0,4,7,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(227,p 0x36d9aa49529071483111ca40e51862883142),(228,p 0xdb6629254941c4a0c3c72903146),(681,p 0xdb65a9254941c4a0c3c62902946),(455,p 0xdaa52924c841c314a)] ?_
  decide +kernel

theorem step121028 : Forces 14 118 13 [1,9,6,0,12,4,7,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step121029 : Forces 14 118 13 [1,9,6,0,0,4,7,12,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5247922106)] ?_
  decide +kernel

theorem step154593 : Forces 14 118 14 [1,9,6,0,0,4,7,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154594 : Forces 14 118 14 [1,9,6,13,0,4,7,0,8,12,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step154595 : Forces 14 118 14 [1,9,6,0,13,4,7,0,8,12,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1b356a1ab495290714830941478e41862083102),(3,p 0x6ad64c841c2108),(2,p 0x1ab5884202108)] ?_
  decide +kernel

theorem step154596 : Forces 14 118 14 [1,9,6,0,0,4,7,13,8,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step154597 : Forces 14 118 14 [1,9,6,0,0,4,7,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121030 : Forces 14 118 13 [1,9,6,0,0,4,7,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step154593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154594⟩, step154595⟩, True.intro⟩, True.intro⟩, step154596⟩, True.intro⟩, True.intro⟩, step154597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121031 : Forces 14 118 13 [1,9,6,0,0,4,7,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73614 : Forces 14 118 12 [1,9,6,0,0,4,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step121026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121027⟩, step121028⟩, True.intro⟩, True.intro⟩, step121029⟩, True.intro⟩, step121030⟩, step121031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38710 : Forces 14 118 11 [1,9,6,0,0,4,7,0,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step73614
  decide +kernel

theorem step20778 : Forces 14 118 10 [1,9,6,0,0,4,7,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38710
  decide +kernel

theorem step20779 : Forces 14 118 10 [1,0,6,9,0,4,7,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step20780 : Forces 14 118 10 [1,0,6,0,9,4,7,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20781 : Forces 14 118 10 [1,0,6,0,0,4,7,9,8,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step20782 : Forces 14 118 10 [1,0,6,0,0,4,7,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20783 : Forces 14 118 10 [1,0,6,0,0,4,7,0,8,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step11050 : Forces 14 118 9 [1,0,6,0,0,4,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20778⟩, True.intro⟩, step20779⟩, step20780⟩, True.intro⟩, True.intro⟩, step20781⟩, True.intro⟩, step20782⟩, step20783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20784 : Forces 14 118 10 [1,0,6,0,0,4,7,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step121032 : Forces 14 118 13 [1,9,6,0,0,4,7,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step121033 : Forces 14 118 13 [1,9,6,12,0,4,7,0,0,8,0,3,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071283111ca40e51862883142),(641,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step121034 : Forces 14 118 13 [1,9,6,0,12,4,7,0,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step154598 : Forces 14 118 14 [1,9,6,0,0,4,7,12,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154599 : Forces 14 118 14 [1,9,6,13,0,4,7,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step154600 : Forces 14 118 14 [1,9,6,0,13,4,7,12,0,8,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x1b356a365250292714930949478e41862083102),(371,p 0xd9ab515292812938949868a41842082102),(1111,p 0xd96b5152528122106)] ?_
  decide +kernel

theorem step154601 : Forces 14 118 14 [1,9,6,0,0,4,7,12,13,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692278c41842082102)] ?_
  decide +kernel

theorem step154602 : Forces 14 118 14 [1,9,6,0,0,4,7,12,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121035 : Forces 14 118 13 [1,9,6,0,0,4,7,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step154598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154599⟩, step154600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154601⟩, True.intro⟩, step154602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154603 : Forces 14 118 14 [1,9,6,0,0,4,7,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step154604 : Forces 14 118 14 [1,9,6,13,0,4,7,0,12,8,0,3,2] [] Required := by
  refine priced 10002 [(313,p 0x1b356a1ab49529071483111ca40e51852882942),(312,p 0x6cd5a86ad254a41c4a0c3c72903146),(625,p 0x6cd5a85ad254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step154605 : Forces 14 118 14 [1,9,6,0,13,4,7,0,12,8,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab495290714830841478e41852082902),(715,p 0x1b316a26420e2106122106)] ?_
  decide +kernel

theorem step154606 : Forces 14 118 14 [1,9,6,0,0,4,7,13,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step154607 : Forces 14 118 14 [1,9,6,0,0,4,7,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121036 : Forces 14 118 13 [1,9,6,0,0,4,7,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step154603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154604⟩, step154605⟩, True.intro⟩, True.intro⟩, step154606⟩, True.intro⟩, True.intro⟩, step154607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121037 : Forces 14 118 13 [1,9,6,0,0,4,7,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step73615 : Forces 14 118 12 [1,9,6,0,0,4,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step121032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121033⟩, step121034⟩, True.intro⟩, True.intro⟩, step121035⟩, step121036⟩, True.intro⟩, step121037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38711 : Forces 14 118 11 [1,9,6,0,0,4,7,0,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step73615
  decide +kernel

theorem step20785 : Forces 14 118 10 [1,9,6,0,0,4,7,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38711
  decide +kernel

theorem step20786 : Forces 14 118 10 [1,0,6,9,0,4,7,0,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step20787 : Forces 14 118 10 [1,0,6,0,9,4,7,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20788 : Forces 14 118 10 [1,0,6,0,0,4,7,9,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20789 : Forces 14 118 10 [1,0,6,0,0,4,7,0,9,8,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20790 : Forces 14 118 10 [1,0,6,0,0,4,7,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41c520c4cf1c831a3082),(31,p 0x1b5ca41c520c4cf1c831a3082),(427,p 0x1b54a41c4a0c44d1883162882),(183,p 0x1954941c4a0c44d1883162882),(183,p 0x1554941c420c44b1483122082),(122,p 0x1554941c420c3cb1483122082),(609,p 0xaa6420e34910830e1882),(61,p 0x26421014a50e1882)] ?_
  decide +kernel

theorem step11051 : Forces 14 118 9 [1,0,6,0,0,4,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20785⟩, True.intro⟩, step20786⟩, step20787⟩, True.intro⟩, True.intro⟩, step20788⟩, step20789⟩, True.intro⟩, step20790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11052 : Forces 14 118 9 [1,0,6,0,0,4,7,0,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4705 : Forces 14 118 8 [1,0,6,0,0,4,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11046⟩, True.intro⟩, step11047⟩, step11048⟩, True.intro⟩, True.intro⟩, step11049⟩, step11050⟩, step11051⟩, step11052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11053 : Forces 14 118 9 [1,0,6,0,0,4,0,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38712 : Forces 14 118 11 [1,8,6,0,0,4,0,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step38713 : Forces 14 118 11 [1,8,6,10,0,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2a94941120e61a3148),(1,p 0xdaaa92941120e61a3148),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step38714 : Forces 14 118 11 [1,8,6,0,10,4,0,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38715 : Forces 14 118 11 [1,8,6,0,0,4,10,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step73616 : Forces 14 118 12 [1,8,6,0,0,4,0,7,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step73617 : Forces 14 118 12 [1,8,6,11,0,4,0,7,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step73618 : Forces 14 118 12 [1,8,6,0,11,4,0,7,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step73619 : Forces 14 118 12 [1,8,6,0,0,4,11,7,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step121038 : Forces 14 118 13 [1,8,6,0,0,4,0,7,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121039 : Forces 14 118 13 [1,8,6,12,0,4,0,7,10,11,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(454,p 0x1b356a2649cc3c62902946),(455,p 0xd96b51120e61a2948)] ?_
  decide +kernel

theorem step121040 : Forces 14 118 13 [1,8,6,0,12,4,0,7,10,11,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step121041 : Forces 14 118 13 [1,8,6,0,0,4,12,7,10,11,0,3,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac6922106)] ?_
  decide +kernel

theorem step121042 : Forces 14 118 13 [1,8,6,0,0,4,0,7,10,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73620 : Forces 14 118 12 [1,8,6,0,0,4,0,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step121038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121039⟩, step121040⟩, True.intro⟩, step121041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73621 : Forces 14 118 12 [1,8,6,0,0,4,0,7,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38716 : Forces 14 118 11 [1,8,6,0,0,4,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73617⟩, step73618⟩, True.intro⟩, step73619⟩, True.intro⟩, True.intro⟩, step73620⟩, step73621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73622 : Forces 14 118 12 [1,8,6,0,0,4,0,7,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73623 : Forces 14 118 12 [1,8,6,11,0,4,0,7,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step73624 : Forces 14 118 12 [1,8,6,0,11,4,0,7,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step73625 : Forces 14 118 12 [1,8,6,0,0,4,11,7,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step121043 : Forces 14 118 13 [1,8,6,0,0,4,0,7,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121044 : Forces 14 118 13 [1,8,6,12,0,4,0,7,11,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step121045 : Forces 14 118 13 [1,8,6,0,12,4,0,7,11,10,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step121046 : Forces 14 118 13 [1,8,6,0,0,4,12,7,11,10,0,3,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac6922106)] ?_
  decide +kernel

theorem step121047 : Forces 14 118 13 [1,8,6,0,0,4,0,7,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step73626 : Forces 14 118 12 [1,8,6,0,0,4,0,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step121043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121044⟩, step121045⟩, True.intro⟩, step121046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73627 : Forces 14 118 12 [1,8,6,0,0,4,0,7,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38717 : Forces 14 118 11 [1,8,6,0,0,4,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73623⟩, step73624⟩, True.intro⟩, step73625⟩, True.intro⟩, step73626⟩, True.intro⟩, step73627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38718 : Forces 14 118 11 [1,8,6,0,0,4,0,7,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20791 : Forces 14 118 10 [1,8,6,0,0,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38713⟩, step38714⟩, True.intro⟩, step38715⟩, True.intro⟩, step38716⟩, step38717⟩, step38718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11054 : Forces 14 118 9 [1,8,6,0,0,4,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20791
  decide +kernel

theorem step11055 : Forces 14 118 9 [1,0,6,8,0,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 10004 [(323,p 0xdb6d96941524e622394818a3162882),(483,p 0xdb6a94941320e61e314818a3122082),(162,p 0x6db54a4a0990730f18a4122082),(484,p 0x6d954a4a0990730d18a4122082),(161,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step20792 : Forces 14 118 10 [1,0,6,0,8,4,0,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73628 : Forces 14 118 12 [1,9,6,0,8,4,0,7,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step73629 : Forces 14 118 12 [1,9,6,11,8,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step73630 : Forces 14 118 12 [1,9,6,0,8,4,11,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step73631 : Forces 14 118 12 [1,9,6,0,8,4,0,7,11,0,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x36d9aa48d520a94730939478c41862083102),(277,p 0x36d94a48a520992730839468c41842082102),(278,p 0x3652944473982108),(278,p 0xd94a50739c2108)] ?_
  decide +kernel

theorem step154608 : Forces 14 118 14 [1,9,6,0,8,4,0,7,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154609 : Forces 14 118 14 [1,9,6,13,8,4,0,7,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step154610 : Forces 14 118 14 [1,9,6,0,8,4,13,7,0,11,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xd9ab515292812938949868c41842082102),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step154611 : Forces 14 118 14 [1,9,6,0,8,4,0,7,13,11,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a0a94730939478e41862083102),(715,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step154612 : Forces 14 118 14 [1,9,6,0,8,4,0,7,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121048 : Forces 14 118 13 [1,9,6,0,8,4,0,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step154608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154609⟩, True.intro⟩, True.intro⟩, step154610⟩, True.intro⟩, step154611⟩, True.intro⟩, step154612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73632 : Forces 14 118 12 [1,9,6,0,8,4,0,7,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step121048
  decide +kernel

theorem step73633 : Forces 14 118 12 [1,9,6,0,8,4,0,7,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38719 : Forces 14 118 11 [1,9,6,0,8,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73629⟩, True.intro⟩, True.intro⟩, step73630⟩, True.intro⟩, step73631⟩, step73632⟩, step73633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20793 : Forces 14 118 10 [1,9,6,0,8,4,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38719
  decide +kernel

theorem step20794 : Forces 14 118 10 [1,0,6,9,8,4,0,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20795 : Forces 14 118 10 [1,0,6,0,8,4,9,7,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20796 : Forces 14 118 10 [1,0,6,0,8,4,0,7,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20797 : Forces 14 118 10 [1,0,6,0,8,4,0,7,0,9,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step20798 : Forces 14 118 10 [1,0,6,0,8,4,0,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step11056 : Forces 14 118 9 [1,0,6,0,8,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20793⟩, True.intro⟩, step20794⟩, True.intro⟩, True.intro⟩, step20795⟩, True.intro⟩, step20796⟩, step20797⟩, step20798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11057 : Forces 14 118 9 [1,0,6,0,0,4,8,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step11058 : Forces 14 118 9 [1,0,6,0,0,4,0,7,8,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a9235482a51cc4cf18831a3082),(1,p 0xdb65a9229482649cc3cd1883122082),(2,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step20799 : Forces 14 118 10 [1,0,6,0,0,4,0,7,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73634 : Forces 14 118 12 [1,9,6,0,0,4,0,7,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73635 : Forces 14 118 12 [1,9,6,11,0,4,0,7,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step73636 : Forces 14 118 12 [1,9,6,0,11,4,0,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73637 : Forces 14 118 12 [1,9,6,0,0,4,11,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step73638 : Forces 14 118 12 [1,9,6,0,0,4,0,7,11,8,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0x366ad435691ab41528e62678c41862083102),(217,p 0x366ad4356916b41528e62268c41842082102),(435,p 0xd9ab51320e61e68841842082102)] ?_
  decide +kernel

theorem step73639 : Forces 14 118 12 [1,9,6,0,0,4,0,7,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38720 : Forces 14 118 11 [1,9,6,0,0,4,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step73634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73635⟩, step73636⟩, True.intro⟩, step73637⟩, True.intro⟩, step73638⟩, True.intro⟩, step73639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20800 : Forces 14 118 10 [1,9,6,0,0,4,0,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38720
  decide +kernel

theorem step20801 : Forces 14 118 10 [1,0,6,9,0,4,0,7,0,8,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step20802 : Forces 14 118 10 [1,0,6,0,9,4,0,7,0,8,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step20803 : Forces 14 118 10 [1,0,6,0,0,4,9,7,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20804 : Forces 14 118 10 [1,0,6,0,0,4,0,7,9,8,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20805 : Forces 14 118 10 [1,0,6,0,0,4,0,7,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step11059 : Forces 14 118 9 [1,0,6,0,0,4,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20800⟩, True.intro⟩, step20801⟩, step20802⟩, True.intro⟩, step20803⟩, True.intro⟩, step20804⟩, True.intro⟩, step20805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11060 : Forces 14 118 9 [1,0,6,0,0,4,0,7,0,0,8,3,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35282649cc44f18831a3082),(122,p 0x6db2d282649cc44d1883122082),(488,p 0x6d929282649cc44d1883122082),(975,p 0x5d325282239cc34910830e1882)] ?_
  decide +kernel

theorem step4706 : Forces 14 118 8 [1,0,6,0,0,4,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11054⟩, True.intro⟩, step11055⟩, step11056⟩, True.intro⟩, step11057⟩, True.intro⟩, step11058⟩, step11059⟩, step11060⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
