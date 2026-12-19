import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6857 : Forces 13 101 7 [1,0,3,0,4,0,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step6858 : Forces 13 101 7 [1,6,3,0,4,0,5,0,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2caa520e44831478c41852082902),(1,p 0xcb2caa520e44831468a41852082902),(4,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step6859 : Forces 13 101 7 [1,0,3,6,4,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step6860 : Forces 13 101 7 [1,0,3,0,4,6,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step14797 : Forces 13 101 8 [1,0,3,0,4,0,5,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step14798 : Forces 13 101 8 [1,7,3,0,4,0,5,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step14799 : Forces 13 101 8 [1,0,3,7,4,0,5,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step14800 : Forces 13 101 8 [1,0,3,0,4,7,5,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step14801 : Forces 13 101 8 [1,0,3,0,4,0,5,6,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step33694 : Forces 13 101 9 [1,0,3,0,4,0,5,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step33695 : Forces 13 101 9 [1,8,3,0,4,0,5,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step33696 : Forces 13 101 9 [1,0,3,8,4,0,5,6,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step33697 : Forces 13 101 9 [1,0,3,0,4,8,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33698 : Forces 13 101 9 [1,0,3,0,4,0,5,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step72708 : Forces 13 101 10 [1,0,3,0,4,0,5,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step72709 : Forces 13 101 10 [1,9,3,0,4,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72710 : Forces 13 101 10 [1,0,3,9,4,0,5,6,0,7,8,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step72711 : Forces 13 101 10 [1,0,3,0,4,9,5,6,0,7,8,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e292612929120831a3082),(104,p 0x64c4a05a4e292612928f1c831a3082),(48,p 0x3262502d2714930f1c831a3082),(19,p 0x19312816938f1c83162882),(200,p 0x19312816938d1883162882),(200,p 0x19312814938d1883162882),(19,p 0x192d2814938d1883162882),(19,p 0xc96940d1483162882),(57,p 0xc96940b1483122082),(38,p 0xc94940b1483122082),(19,p 0xa94940b1483122082),(915,p 0x14948910830e1882)] ?_
  decide +kernel

theorem step72712 : Forces 13 101 10 [1,0,3,0,4,0,5,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step33699 : Forces 13 101 9 [1,0,3,0,4,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step72708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72709⟩, True.intro⟩, step72710⟩, True.intro⟩, step72711⟩, True.intro⟩, True.intro⟩, step72712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14802 : Forces 13 101 8 [1,0,3,0,4,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step33694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33695⟩, True.intro⟩, step33696⟩, True.intro⟩, step33697⟩, True.intro⟩, True.intro⟩, step33698⟩, True.intro⟩, step33699⟩, True.intro⟩
  decide +kernel

theorem step33700 : Forces 13 101 9 [1,0,3,0,4,0,5,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step33701 : Forces 13 101 9 [1,8,3,0,4,0,5,6,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33702 : Forces 13 101 9 [1,0,3,8,4,0,5,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step33703 : Forces 13 101 9 [1,0,3,0,4,8,5,6,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e312612929120831a3082),(1000,p 0x653252812938b10830e1882),(334,p 0x32992940b10830e1882),(333,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step33704 : Forces 13 101 9 [1,0,3,0,4,0,5,6,8,0,7,2] [] Required := by
  refine priced 10002 [(658,p 0x19314918a40c51c992628f1883162882),(263,p 0xc98a48b52098e628b1483122082),(395,p 0xe630910830e1882),(395,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step132335 : Forces 13 101 11 [1,0,3,0,4,0,5,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132336 : Forces 13 101 11 [1,10,3,0,4,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step132337 : Forces 13 101 11 [1,0,3,10,4,0,5,6,0,8,7,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step132338 : Forces 13 101 11 [1,0,3,0,4,10,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step132339 : Forces 13 101 11 [1,0,3,0,4,0,5,6,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step72713 : Forces 13 101 10 [1,0,3,0,4,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step132335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132336⟩, True.intro⟩, step132337⟩, True.intro⟩, step132338⟩, True.intro⟩, True.intro⟩, step132339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33705 : Forces 13 101 9 [1,0,3,0,4,0,5,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step72713
  decide +kernel

theorem step14803 : Forces 13 101 8 [1,0,3,0,4,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step33700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33701⟩, True.intro⟩, step33702⟩, True.intro⟩, step33703⟩, True.intro⟩, True.intro⟩, step33704⟩, step33705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6861 : Forces 13 101 7 [1,0,3,0,4,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step14797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14798⟩, True.intro⟩, step14799⟩, True.intro⟩, step14800⟩, True.intro⟩, True.intro⟩, step14801⟩, step14802⟩, step14803⟩, True.intro⟩
  decide +kernel

theorem step14804 : Forces 13 101 8 [1,0,3,0,4,0,5,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step72714 : Forces 13 101 10 [1,7,3,0,4,0,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step72715 : Forces 13 101 10 [1,7,3,9,4,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step72716 : Forces 13 101 10 [1,7,3,0,4,9,5,0,6,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98a495290712830941478c41852082902),(313,p 0xcaa52924c841c2108),(1562,p 0x32a94a4884202108),(1250,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step72717 : Forces 13 101 10 [1,7,3,0,4,0,5,9,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a48c520528e4c931478a41852082902),(1667,p 0xc94a5063182108)] ?_
  decide +kernel

theorem step301341 : Forces 13 101 13 [1,7,3,0,4,0,5,0,6,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step301342 : Forces 13 101 13 [1,7,3,12,4,0,5,0,6,9,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step301343 : Forces 13 101 13 [1,7,3,0,4,12,5,0,6,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b495290712830841468c41852082902),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step301344 : Forces 13 101 13 [1,7,3,0,4,0,5,12,6,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step375956 : Forces 13 101 14 [1,7,3,0,4,0,5,0,6,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step375957 : Forces 13 101 14 [1,7,3,13,4,0,5,0,6,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step446325 : Forces 13 101 17 [1,7,3,0,4,13,5,0,6,9,12,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step446326 : Forces 13 101 17 [1,7,3,16,4,13,5,0,6,9,12,2] [] Required := by
  refine collision 2 5 9 12 23 ?_
  decide +kernel

theorem step446327 : Forces 13 101 17 [1,7,3,0,4,13,5,16,6,9,12,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step437956 : Forces 13 101 16 [1,7,3,0,4,13,5,0,6,9,12,2] [] Required := by
  refine splitGap ?_ step446325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417291 : Forces 13 101 15 [1,7,3,0,4,13,5,0,6,9,12,2] [] Required := by
  refine advance 8 10 ?_ step437956
  decide +kernel

theorem step375958 : Forces 13 101 14 [1,7,3,0,4,13,5,0,6,9,12,2] [] Required := by
  refine advance 10 12 ?_ step417291
  decide +kernel

theorem step375959 : Forces 13 101 14 [1,7,3,0,4,0,5,13,6,9,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step301345 : Forces 13 101 13 [1,7,3,0,4,0,5,0,6,9,12,2] [] Required := by
  refine splitGap ?_ step375956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375957⟩, True.intro⟩, step375958⟩, True.intro⟩, step375959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208858 : Forces 13 101 12 [1,7,3,0,4,0,5,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step301341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301342⟩, True.intro⟩, step301343⟩, True.intro⟩, step301344⟩, True.intro⟩, True.intro⟩, step301345⟩, True.intro⟩
  decide +kernel

theorem step132340 : Forces 13 101 11 [1,7,3,0,4,0,5,0,6,9,0,2] [] Required := by
  refine advance 0 3 ?_ step208858
  decide +kernel

theorem step72718 : Forces 13 101 10 [1,7,3,0,4,0,5,0,6,9,0,2] [] Required := by
  refine advance 1 3 ?_ step132340
  decide +kernel

theorem step72719 : Forces 13 101 10 [1,7,3,0,4,0,5,0,6,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33706 : Forces 13 101 9 [1,7,3,0,4,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step72714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72715⟩, True.intro⟩, step72716⟩, True.intro⟩, step72717⟩, True.intro⟩, step72718⟩, step72719⟩, True.intro⟩
  decide +kernel

theorem step14805 : Forces 13 101 8 [1,7,3,0,4,0,5,0,6,0,0,2] [] Required := by
  refine advance 0 2 ?_ step33706
  decide +kernel

theorem step14806 : Forces 13 101 8 [1,0,3,7,4,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step14807 : Forces 13 101 8 [1,0,3,0,4,7,5,0,6,0,0,2] [] Required := by
  refine priced 5001 [(274,p 0x659314932620e290614828f1c831e3882),(21,p 0x659314932520e250612828f1c831e3882),(56,p 0x659314910840d14830e1882),(309,p 0xcaa529221080e1882)] ?_
  decide +kernel

theorem step14808 : Forces 13 101 8 [1,0,3,0,4,0,5,7,6,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step14809 : Forces 13 101 8 [1,0,3,0,4,0,5,0,6,7,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a862d264c41ca94628f1c831a3082),(223,p 0x64c5a862d254941c78e628b1483162882),(888,p 0x64c5a862d24c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step33707 : Forces 13 101 9 [1,0,3,0,4,0,5,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step33708 : Forces 13 101 9 [1,8,3,0,4,0,5,0,6,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33709 : Forces 13 101 9 [1,0,3,8,4,0,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(263,p 0x64c52499283911cc5122082),(790,p 0x64b52499283911cc5122082)] ?_
  decide +kernel

theorem step33710 : Forces 13 101 9 [1,0,3,0,4,8,5,0,6,0,7,2] [] Required := by
  refine priced 10003 [(472,p 0x19314932520e250612828f1c831a3082),(566,p 0xc98a493250710830b14830e1882),(377,p 0x64a524990838b10830e1882),(377,p 0x529421080e1882)] ?_
  decide +kernel

theorem step33711 : Forces 13 101 9 [1,0,3,0,4,0,5,8,6,0,7,2] [] Required := by
  refine priced 51 [(1,p 0x19314918a40b51c992628f1883162882),(2,p 0x19314918a40b51c992628d1883162882),(1,p 0xc98a48c520992628d1883162882),(1,p 0xc98a48c520990628d1883162882),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step33712 : Forces 13 101 9 [1,0,3,0,4,0,5,0,6,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step14810 : Forces 13 101 8 [1,0,3,0,4,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step33707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33708⟩, True.intro⟩, step33709⟩, True.intro⟩, step33710⟩, True.intro⟩, step33711⟩, True.intro⟩, step33712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6862 : Forces 13 101 7 [1,0,3,0,4,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step14804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14805⟩, True.intro⟩, step14806⟩, True.intro⟩, step14807⟩, True.intro⟩, step14808⟩, True.intro⟩, step14809⟩, step14810⟩, True.intro⟩
  decide +kernel

theorem step14811 : Forces 13 101 8 [1,0,3,0,4,0,5,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step14812 : Forces 13 101 8 [1,7,3,0,4,0,5,0,0,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8caa520e44831458a41852082902),(1429,p 0x19316a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step14813 : Forces 13 101 8 [1,0,3,7,4,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4659250726418a1cc4162882),(1,p 0x3262d4653250722398a18c4122082),(1,p 0x19316a26990838f18c50e1882)] ?_
  decide +kernel

theorem step14814 : Forces 13 101 8 [1,0,3,0,4,7,5,0,0,6,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step33713 : Forces 13 101 9 [1,0,3,0,4,0,5,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step33714 : Forces 13 101 9 [1,8,3,0,4,0,5,7,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step33715 : Forces 13 101 9 [1,0,3,8,4,0,5,7,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step33716 : Forces 13 101 9 [1,0,3,0,4,8,5,7,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step33717 : Forces 13 101 9 [1,0,3,0,4,0,5,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step72720 : Forces 13 101 10 [1,0,3,0,4,0,5,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step72721 : Forces 13 101 10 [1,9,3,0,4,0,5,7,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72722 : Forces 13 101 10 [1,0,3,9,4,0,5,7,0,6,8,2] [] Required := by
  refine collision 2 5 9 12 16 ?_
  decide +kernel

theorem step72723 : Forces 13 101 10 [1,0,3,0,4,9,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step72724 : Forces 13 101 10 [1,0,3,0,4,0,5,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step33718 : Forces 13 101 9 [1,0,3,0,4,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step72720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72721⟩, True.intro⟩, step72722⟩, True.intro⟩, step72723⟩, True.intro⟩, True.intro⟩, step72724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14815 : Forces 13 101 8 [1,0,3,0,4,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step33713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33714⟩, True.intro⟩, step33715⟩, True.intro⟩, step33716⟩, True.intro⟩, True.intro⟩, step33717⟩, True.intro⟩, step33718⟩, True.intro⟩
  decide +kernel

theorem step14816 : Forces 13 101 8 [1,0,3,0,4,0,5,0,7,6,0,2] [] Required := by
  refine priced 10002 [(357,p 0x64c5a862d264c41ca94628f1c831a3082),(179,p 0x64c5a862d254941c78e628b1483162882),(357,p 0x64c5a862d254941c78e628b14830e1882),(536,p 0x64c5a862d24c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step33719 : Forces 13 101 9 [1,0,3,0,4,0,5,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step33720 : Forces 13 101 9 [1,8,3,0,4,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33721 : Forces 13 101 9 [1,0,3,8,4,0,5,0,0,6,7,2] [] Required := by
  refine collision 2 5 9 12 15 ?_
  decide +kernel

theorem step33722 : Forces 13 101 9 [1,0,3,0,4,8,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step33723 : Forces 13 101 9 [1,0,3,0,4,0,5,8,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step33724 : Forces 13 101 9 [1,0,3,0,4,0,5,0,8,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step14817 : Forces 13 101 8 [1,0,3,0,4,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step33719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33720⟩, True.intro⟩, step33721⟩, True.intro⟩, step33722⟩, True.intro⟩, step33723⟩, step33724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6863 : Forces 13 101 7 [1,0,3,0,4,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14812⟩, True.intro⟩, step14813⟩, True.intro⟩, step14814⟩, True.intro⟩, step14815⟩, step14816⟩, True.intro⟩, step14817⟩, True.intro⟩
  decide +kernel

theorem step14818 : Forces 13 101 8 [1,0,3,0,4,0,5,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step14819 : Forces 13 101 8 [1,7,3,0,4,0,5,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14820 : Forces 13 101 8 [1,0,3,7,4,0,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step14821 : Forces 13 101 8 [1,0,3,0,4,7,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step72725 : Forces 13 101 10 [1,0,3,0,4,0,5,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step72726 : Forces 13 101 10 [1,9,3,0,4,0,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step72727 : Forces 13 101 10 [1,0,3,9,4,0,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step72728 : Forces 13 101 10 [1,0,3,0,4,9,5,7,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step72729 : Forces 13 101 10 [1,0,3,0,4,0,5,7,9,0,6,2] [] Required := by
  refine priced 10002 [(811,p 0x19314918a40c51c992628f1883162882),(270,p 0xa52878e628b14830e1882)] ?_
  decide +kernel

theorem step132341 : Forces 13 101 11 [1,0,3,0,4,0,5,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step446328 : Forces 13 101 17 [1,10,3,0,4,0,5,7,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446329 : Forces 13 101 17 [1,10,3,16,4,0,5,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step450639 : Forces 13 101 19 [1,10,3,0,4,16,5,7,0,9,6,2] [18] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step450640 : Forces 13 101 19 [1,10,3,18,4,16,5,7,0,9,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step450641 : Forces 13 101 19 [1,10,3,0,4,16,5,7,18,9,6,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step449770 : Forces 13 101 18 [1,10,3,0,4,16,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step450639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446330 : Forces 13 101 17 [1,10,3,0,4,16,5,7,0,9,6,2] [] Required := by
  refine advance 9 12 ?_ step449770
  decide +kernel

theorem step450642 : Forces 13 101 19 [1,10,3,0,4,0,5,7,16,9,6,2] [18] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step450643 : Forces 13 101 19 [1,10,3,18,4,0,5,7,16,9,6,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step450644 : Forces 13 101 19 [1,10,3,0,4,18,5,7,16,9,6,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step449771 : Forces 13 101 18 [1,10,3,0,4,0,5,7,16,9,6,2] [] Required := by
  refine splitGap ?_ step450642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450643⟩, True.intro⟩, step450644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446331 : Forces 13 101 17 [1,10,3,0,4,0,5,7,16,9,6,2] [] Required := by
  refine advance 9 12 ?_ step449771
  decide +kernel

theorem step437957 : Forces 13 101 16 [1,10,3,0,4,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step446328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446329⟩, True.intro⟩, step446330⟩, True.intro⟩, True.intro⟩, step446331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417292 : Forces 13 101 15 [1,10,3,0,4,0,5,7,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step437957
  decide +kernel

theorem step375960 : Forces 13 101 14 [1,10,3,0,4,0,5,7,0,9,6,2] [] Required := by
  refine advance 0 3 ?_ step417292
  decide +kernel

theorem step301346 : Forces 13 101 13 [1,10,3,0,4,0,5,7,0,9,6,2] [] Required := by
  refine advance 1 3 ?_ step375960
  decide +kernel

theorem step208859 : Forces 13 101 12 [1,10,3,0,4,0,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step301346
  decide +kernel

theorem step132342 : Forces 13 101 11 [1,10,3,0,4,0,5,7,0,9,6,2] [] Required := by
  refine advance 0 2 ?_ step208859
  decide +kernel

theorem step132343 : Forces 13 101 11 [1,0,3,10,4,0,5,7,0,9,6,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step132344 : Forces 13 101 11 [1,0,3,0,4,10,5,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step132345 : Forces 13 101 11 [1,0,3,0,4,0,5,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step72730 : Forces 13 101 10 [1,0,3,0,4,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step132341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132342⟩, True.intro⟩, step132343⟩, True.intro⟩, step132344⟩, True.intro⟩, True.intro⟩, step132345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33725 : Forces 13 101 9 [1,0,3,0,4,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step72725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72726⟩, True.intro⟩, step72727⟩, True.intro⟩, step72728⟩, True.intro⟩, True.intro⟩, step72729⟩, step72730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14822 : Forces 13 101 8 [1,0,3,0,4,0,5,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33725
  decide +kernel

theorem step72731 : Forces 13 101 10 [1,0,3,0,4,0,5,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step208860 : Forces 13 101 12 [1,9,3,0,4,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step208861 : Forces 13 101 12 [1,9,3,11,4,0,5,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417293 : Forces 13 101 15 [1,9,3,0,4,11,5,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417294 : Forces 13 101 15 [1,9,3,14,4,11,5,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449772 : Forces 13 101 18 [1,9,3,0,4,11,5,14,7,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449773 : Forces 13 101 18 [1,9,3,17,4,11,5,14,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step449774 : Forces 13 101 18 [1,9,3,0,4,11,5,14,7,17,6,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step446332 : Forces 13 101 17 [1,9,3,0,4,11,5,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step449772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437958 : Forces 13 101 16 [1,9,3,0,4,11,5,14,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step446332
  decide +kernel

theorem step417295 : Forces 13 101 15 [1,9,3,0,4,11,5,14,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step437958
  decide +kernel

theorem step417296 : Forces 13 101 15 [1,9,3,0,4,11,5,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step375961 : Forces 13 101 14 [1,9,3,0,4,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step417293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417295⟩, True.intro⟩, step417296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301347 : Forces 13 101 13 [1,9,3,0,4,11,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step375961
  decide +kernel

theorem step208862 : Forces 13 101 12 [1,9,3,0,4,11,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301347
  decide +kernel

theorem step417297 : Forces 13 101 15 [1,9,3,0,4,0,5,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417298 : Forces 13 101 15 [1,9,3,14,4,0,5,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step417299 : Forces 13 101 15 [1,9,3,0,4,14,5,11,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step437959 : Forces 13 101 16 [1,9,3,0,4,0,5,11,7,14,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step437960 : Forces 13 101 16 [1,9,3,15,4,0,5,11,7,14,6,2] [] Required := by
  refine collision 2 5 9 12 22 ?_
  decide +kernel

theorem step437961 : Forces 13 101 16 [1,9,3,0,4,15,5,11,7,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step417300 : Forces 13 101 15 [1,9,3,0,4,0,5,11,7,14,6,2] [] Required := by
  refine splitGap ?_ step437959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437960⟩, True.intro⟩, step437961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375962 : Forces 13 101 14 [1,9,3,0,4,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step417297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417298⟩, True.intro⟩, step417299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301348 : Forces 13 101 13 [1,9,3,0,4,0,5,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step375962
  decide +kernel

theorem step208863 : Forces 13 101 12 [1,9,3,0,4,0,5,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301348
  decide +kernel

theorem step208864 : Forces 13 101 12 [1,9,3,0,4,0,5,0,7,11,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e3c731458841842082102),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step132346 : Forces 13 101 11 [1,9,3,0,4,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step208860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208861⟩, True.intro⟩, step208862⟩, True.intro⟩, step208863⟩, True.intro⟩, step208864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72732 : Forces 13 101 10 [1,9,3,0,4,0,5,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132346
  decide +kernel

theorem step72733 : Forces 13 101 10 [1,0,3,9,4,0,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(682,p 0xc98a499250726418a1cc4162882),(227,p 0xc98a493250722398a18c4162882),(227,p 0xc98a493250722398a18c4122082),(228,p 0x64b524992838f1cc5122082)] ?_
  decide +kernel

theorem step132347 : Forces 13 101 11 [1,0,3,0,4,9,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132348 : Forces 13 101 11 [1,10,3,0,4,9,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132349 : Forces 13 101 11 [1,0,3,10,4,9,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step132350 : Forces 13 101 11 [1,0,3,0,4,9,5,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48b1483122082),(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step132351 : Forces 13 101 11 [1,0,3,0,4,9,5,0,7,10,6,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step72734 : Forces 13 101 10 [1,0,3,0,4,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step132347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132348⟩, True.intro⟩, step132349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132350⟩, True.intro⟩, step132351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72735 : Forces 13 101 10 [1,0,3,0,4,0,5,9,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f1c83162882)] ?_
  decide +kernel

theorem step72736 : Forces 13 101 10 [1,0,3,0,4,0,5,0,7,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33726 : Forces 13 101 9 [1,0,3,0,4,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step72731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72732⟩, True.intro⟩, step72733⟩, True.intro⟩, step72734⟩, True.intro⟩, step72735⟩, True.intro⟩, step72736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14823 : Forces 13 101 8 [1,0,3,0,4,0,5,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33726
  decide +kernel

theorem step72737 : Forces 13 101 10 [1,0,3,0,4,0,5,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step72738 : Forces 13 101 10 [1,9,3,0,4,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step72739 : Forces 13 101 10 [1,0,3,9,4,0,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step72740 : Forces 13 101 10 [1,0,3,0,4,9,5,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step132352 : Forces 13 101 11 [1,0,3,0,4,0,5,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132353 : Forces 13 101 11 [1,10,3,0,4,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step132354 : Forces 13 101 11 [1,0,3,10,4,0,5,9,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step132355 : Forces 13 101 11 [1,0,3,0,4,10,5,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step132356 : Forces 13 101 11 [1,0,3,0,4,0,5,9,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step72741 : Forces 13 101 10 [1,0,3,0,4,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step132352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132353⟩, True.intro⟩, step132354⟩, True.intro⟩, step132355⟩, True.intro⟩, True.intro⟩, step132356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72742 : Forces 13 101 10 [1,0,3,0,4,0,5,0,9,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step33727 : Forces 13 101 9 [1,0,3,0,4,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step72737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72738⟩, True.intro⟩, step72739⟩, True.intro⟩, step72740⟩, True.intro⟩, step72741⟩, step72742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14824 : Forces 13 101 8 [1,0,3,0,4,0,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step33727
  decide +kernel

theorem step6864 : Forces 13 101 7 [1,0,3,0,4,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step14818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14819⟩, True.intro⟩, step14820⟩, True.intro⟩, step14821⟩, True.intro⟩, step14822⟩, step14823⟩, step14824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2801 : Forces 13 101 6 [1,0,3,0,4,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6858⟩, True.intro⟩, step6859⟩, True.intro⟩, step6860⟩, True.intro⟩, step6861⟩, step6862⟩, step6863⟩, step6864⟩, True.intro⟩
  decide +kernel

end Pure13L101
