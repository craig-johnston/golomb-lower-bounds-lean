import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30233 : Forces 14 118 11 [1,3,0,0,7,0,0,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step30234 : Forces 14 118 11 [1,3,10,0,7,0,0,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x14a5133c63182108),(2500,p 0x1e318c)] ?_
  decide +kernel

theorem step30235 : Forces 14 118 11 [1,3,0,10,7,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step30236 : Forces 14 118 11 [1,3,0,0,7,10,0,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step55755 : Forces 14 118 12 [1,3,0,0,7,0,10,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55756 : Forces 14 118 12 [1,3,11,0,7,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step96071 : Forces 14 118 13 [1,3,0,11,7,0,10,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96072 : Forces 14 118 13 [1,3,12,11,7,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137975 : Forces 14 118 14 [1,3,0,11,7,12,10,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137976 : Forces 14 118 14 [1,3,13,11,7,12,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137977 : Forces 14 118 14 [1,3,0,11,7,12,10,13,5,0,9,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step137978 : Forces 14 118 14 [1,3,0,11,7,12,10,0,5,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step96073 : Forces 14 118 13 [1,3,0,11,7,12,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137977⟩, True.intro⟩, step137978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96074 : Forces 14 118 13 [1,3,0,11,7,0,10,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96075 : Forces 14 118 13 [1,3,0,11,7,0,10,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55757 : Forces 14 118 12 [1,3,0,11,7,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96072⟩, True.intro⟩, True.intro⟩, step96073⟩, True.intro⟩, step96074⟩, True.intro⟩, step96075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96076 : Forces 14 118 13 [1,3,0,0,7,11,10,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96077 : Forces 14 118 13 [1,3,12,0,7,11,10,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137979 : Forces 14 118 14 [1,3,0,12,7,11,10,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137980 : Forces 14 118 14 [1,3,13,12,7,11,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137981 : Forces 14 118 14 [1,3,0,12,7,11,10,13,5,0,9,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step137982 : Forces 14 118 14 [1,3,0,12,7,11,10,0,5,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step96078 : Forces 14 118 13 [1,3,0,12,7,11,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137981⟩, True.intro⟩, step137982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96079 : Forces 14 118 13 [1,3,0,0,7,11,10,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96080 : Forces 14 118 13 [1,3,0,0,7,11,10,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55758 : Forces 14 118 12 [1,3,0,0,7,11,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96077⟩, step96078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96079⟩, True.intro⟩, step96080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96081 : Forces 14 118 13 [1,3,0,0,7,0,10,11,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step96082 : Forces 14 118 13 [1,3,12,0,7,0,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137983 : Forces 14 118 14 [1,3,0,12,7,0,10,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137984 : Forces 14 118 14 [1,3,13,12,7,0,10,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163962 : Forces 14 118 15 [1,3,0,12,7,13,10,11,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163963 : Forces 14 118 15 [1,3,14,12,7,13,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163964 : Forces 14 118 15 [1,3,0,12,7,13,10,11,5,14,9,6,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step137985 : Forces 14 118 14 [1,3,0,12,7,13,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step163962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137986 : Forces 14 118 14 [1,3,0,12,7,0,10,11,5,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step96083 : Forces 14 118 13 [1,3,0,12,7,0,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137984⟩, True.intro⟩, True.intro⟩, step137985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137987 : Forces 14 118 14 [1,3,0,0,7,12,10,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step137988 : Forces 14 118 14 [1,3,13,0,7,12,10,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163965 : Forces 14 118 15 [1,3,0,13,7,12,10,11,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163966 : Forces 14 118 15 [1,3,14,13,7,12,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163967 : Forces 14 118 15 [1,3,0,13,7,12,10,11,5,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step137989 : Forces 14 118 14 [1,3,0,13,7,12,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step163965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137990 : Forces 14 118 14 [1,3,0,0,7,12,10,11,5,13,9,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step96084 : Forces 14 118 13 [1,3,0,0,7,12,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step137987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137988⟩, step137989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96085 : Forces 14 118 13 [1,3,0,0,7,0,10,11,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55759 : Forces 14 118 12 [1,3,0,0,7,0,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96082⟩, step96083⟩, True.intro⟩, step96084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55760 : Forces 14 118 12 [1,3,0,0,7,0,10,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30237 : Forces 14 118 11 [1,3,0,0,7,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step55755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55756⟩, step55757⟩, True.intro⟩, step55758⟩, True.intro⟩, step55759⟩, True.intro⟩, step55760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30238 : Forces 14 118 11 [1,3,0,0,7,0,0,10,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step30239 : Forces 14 118 11 [1,3,0,0,7,0,0,0,5,10,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16398 : Forces 14 118 10 [1,3,0,0,7,0,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step30233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30234⟩, step30235⟩, True.intro⟩, step30236⟩, step30237⟩, step30238⟩, True.intro⟩, step30239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16399 : Forces 14 118 10 [1,3,0,0,0,7,0,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30240 : Forces 14 118 11 [1,3,9,0,0,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step30241 : Forces 14 118 11 [1,3,9,10,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10003 [(676,p 0x6db35492ea92730f1ca40c51862883142),(135,p 0xdae52924d11ce61a2948),(270,p 0x36a94a493447398314a),(676,p 0x32a94a493447398294a),(135,p 0xc94a513447398294a),(135,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step30242 : Forces 14 118 11 [1,3,9,0,10,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(690,p 0x6db35492ea92730939478c41862083102),(1034,p 0x36a94a4933c73982108),(345,p 0x294a2239ce)] ?_
  decide +kernel

theorem step55761 : Forces 14 118 12 [1,3,9,0,0,7,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step55762 : Forces 14 118 12 [1,3,9,11,0,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xdaa529225081a2948),(1,p 0x2ea94a489420294a)] ?_
  decide +kernel

theorem step55763 : Forces 14 118 12 [1,3,9,0,11,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step55764 : Forces 14 118 12 [1,3,9,0,0,7,10,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x17294a162108)] ?_
  decide +kernel

theorem step55765 : Forces 14 118 12 [1,3,9,0,0,7,10,0,5,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step55766 : Forces 14 118 12 [1,3,9,0,0,7,10,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30243 : Forces 14 118 11 [1,3,9,0,0,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55762⟩, step55763⟩, True.intro⟩, True.intro⟩, step55764⟩, True.intro⟩, step55765⟩, step55766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30244 : Forces 14 118 11 [1,3,9,0,0,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step30245 : Forces 14 118 11 [1,3,9,0,0,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step30246 : Forces 14 118 11 [1,3,9,0,0,7,0,0,5,0,10,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e52924d11ce61a58841842082102),(2857,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step16400 : Forces 14 118 10 [1,3,9,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30241⟩, step30242⟩, True.intro⟩, step30243⟩, step30244⟩, True.intro⟩, step30245⟩, step30246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30247 : Forces 14 118 11 [1,3,0,9,0,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step30248 : Forces 14 118 11 [1,3,10,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step30249 : Forces 14 118 11 [1,3,0,9,10,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(172,p 0x6db354936a94730939441c834618830c2),(518,p 0x6db35492ea92730939439c834618830c2),(172,p 0x6db35492ea92730839439c834518828c2),(345,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step55767 : Forces 14 118 12 [1,3,0,9,0,7,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96086 : Forces 14 118 13 [1,3,11,9,0,7,10,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step96087 : Forces 14 118 13 [1,3,11,9,12,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96088 : Forces 14 118 13 [1,3,11,9,0,7,10,12,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96089 : Forces 14 118 13 [1,3,11,9,0,7,10,0,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96090 : Forces 14 118 13 [1,3,11,9,0,7,10,0,5,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step55768 : Forces 14 118 12 [1,3,11,9,0,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96087⟩, True.intro⟩, True.intro⟩, step96088⟩, True.intro⟩, step96089⟩, step96090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96091 : Forces 14 118 13 [1,3,0,9,11,7,10,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96092 : Forces 14 118 13 [1,3,12,9,11,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96093 : Forces 14 118 13 [1,3,0,9,11,7,10,12,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96094 : Forces 14 118 13 [1,3,0,9,11,7,10,0,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step96095 : Forces 14 118 13 [1,3,0,9,11,7,10,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step55769 : Forces 14 118 12 [1,3,0,9,11,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96093⟩, True.intro⟩, step96094⟩, step96095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96096 : Forces 14 118 13 [1,3,0,9,0,7,10,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96097 : Forces 14 118 13 [1,3,12,9,0,7,10,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step96098 : Forces 14 118 13 [1,3,0,9,12,7,10,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step96099 : Forces 14 118 13 [1,3,0,9,0,7,10,11,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step137991 : Forces 14 118 14 [1,3,0,9,0,7,10,11,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137992 : Forces 14 118 14 [1,3,13,9,0,7,10,11,5,0,12,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step137993 : Forces 14 118 14 [1,3,0,9,13,7,10,11,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step137994 : Forces 14 118 14 [1,3,0,9,0,7,10,11,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96100 : Forces 14 118 13 [1,3,0,9,0,7,10,11,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step137991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137992⟩, True.intro⟩, step137993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55770 : Forces 14 118 12 [1,3,0,9,0,7,10,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96097⟩, True.intro⟩, step96098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96099⟩, step96100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96101 : Forces 14 118 13 [1,3,0,9,0,7,10,0,5,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96102 : Forces 14 118 13 [1,3,12,9,0,7,10,0,5,11,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step96103 : Forces 14 118 13 [1,3,0,9,12,7,10,0,5,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96104 : Forces 14 118 13 [1,3,0,9,0,7,10,12,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96105 : Forces 14 118 13 [1,3,0,9,0,7,10,0,5,11,12,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55771 : Forces 14 118 12 [1,3,0,9,0,7,10,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step96101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96102⟩, True.intro⟩, step96103⟩, True.intro⟩, True.intro⟩, step96104⟩, True.intro⟩, True.intro⟩, step96105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55772 : Forces 14 118 12 [1,3,0,9,0,7,10,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30250 : Forces 14 118 11 [1,3,0,9,0,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55768⟩, True.intro⟩, step55769⟩, True.intro⟩, True.intro⟩, step55770⟩, True.intro⟩, step55771⟩, step55772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55773 : Forces 14 118 12 [1,3,0,9,0,7,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step55774 : Forces 14 118 12 [1,3,11,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step55775 : Forces 14 118 12 [1,3,0,9,11,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939449c834618830c2),(416,p 0x36d9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step96106 : Forces 14 118 13 [1,3,0,9,0,7,11,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96107 : Forces 14 118 13 [1,3,12,9,0,7,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96108 : Forces 14 118 13 [1,3,0,9,12,7,11,10,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step137995 : Forces 14 118 14 [1,3,0,9,0,7,11,10,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step137996 : Forces 14 118 14 [1,3,13,9,0,7,11,10,5,12,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step137997 : Forces 14 118 14 [1,3,0,9,13,7,11,10,5,12,0,6,2] [] Required := by
  refine priced 50 [(1,p 0x1b356a1ab48d5a05ace34618830c2),(1,p 0x1b356a1ab48d5a05ace34518828c2),(1,p 0xd9ab50d5a46ad034518828c2),(3,p 0x365ad424418820c2)] ?_
  decide +kernel

theorem step137998 : Forces 14 118 14 [1,3,0,9,0,7,11,10,5,12,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step96109 : Forces 14 118 13 [1,3,0,9,0,7,11,10,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step137995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137996⟩, True.intro⟩, step137997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96110 : Forces 14 118 13 [1,3,0,9,0,7,11,10,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55776 : Forces 14 118 12 [1,3,0,9,0,7,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96107⟩, True.intro⟩, step96108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96109⟩, step96110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55777 : Forces 14 118 12 [1,3,0,9,0,7,0,10,5,11,0,6,2] [] Required := by
  refine priced 10002 [(573,p 0x366ad435691ab41528e626394834618830c2),(104,p 0x1b356a18b49524e61e314824418820c2),(208,p 0x1b356a16b49324e61a314824418820c2),(209,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step96111 : Forces 14 118 13 [1,3,0,9,0,7,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step96112 : Forces 14 118 13 [1,3,12,9,0,7,0,10,5,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96113 : Forces 14 118 13 [1,3,0,9,12,7,0,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step96114 : Forces 14 118 13 [1,3,0,9,0,7,12,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step96115 : Forces 14 118 13 [1,3,0,9,0,7,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55778 : Forces 14 118 12 [1,3,0,9,0,7,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96112⟩, True.intro⟩, step96113⟩, True.intro⟩, step96114⟩, True.intro⟩, True.intro⟩, step96115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30251 : Forces 14 118 11 [1,3,0,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55774⟩, True.intro⟩, step55775⟩, True.intro⟩, step55776⟩, True.intro⟩, True.intro⟩, step55777⟩, step55778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55779 : Forces 14 118 12 [1,3,0,9,0,7,0,0,5,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step55780 : Forces 14 118 12 [1,3,11,9,0,7,0,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55781 : Forces 14 118 12 [1,3,0,9,11,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step96116 : Forces 14 118 13 [1,3,0,9,0,7,11,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96117 : Forces 14 118 13 [1,3,12,9,0,7,11,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96118 : Forces 14 118 13 [1,3,0,9,12,7,11,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96119 : Forces 14 118 13 [1,3,0,9,0,7,11,12,5,10,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d6822394834518828c2),(370,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step96120 : Forces 14 118 13 [1,3,0,9,0,7,11,0,5,10,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55782 : Forces 14 118 12 [1,3,0,9,0,7,11,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96117⟩, True.intro⟩, step96118⟩, True.intro⟩, True.intro⟩, step96119⟩, True.intro⟩, True.intro⟩, step96120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96121 : Forces 14 118 13 [1,3,0,9,0,7,0,11,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step96122 : Forces 14 118 13 [1,3,12,9,0,7,0,11,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96123 : Forces 14 118 13 [1,3,0,9,12,7,0,11,5,10,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step96124 : Forces 14 118 13 [1,3,0,9,0,7,12,11,5,10,0,6,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step96125 : Forces 14 118 13 [1,3,0,9,0,7,0,11,5,10,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55783 : Forces 14 118 12 [1,3,0,9,0,7,0,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96122⟩, True.intro⟩, step96123⟩, True.intro⟩, step96124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55784 : Forces 14 118 12 [1,3,0,9,0,7,0,0,5,10,11,6,2] [] Required := by
  refine priced 10002 [(31,p 0x5d528e622394834518828c2),(550,p 0x5d524e622394834518828c2),(31,p 0x55524e62231482c418820c2),(137,p 0x55320e61e31482c418820c2),(352,p 0x55320e61e314824418820c2),(107,p 0x55120e61e294824318818c2),(31,p 0x113c7398294a1c318818c2),(351,p 0x88e738529418c6),(31,p 0x842018c6)] ?_
  decide +kernel

theorem step30252 : Forces 14 118 11 [1,3,0,9,0,7,0,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step55779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55780⟩, True.intro⟩, step55781⟩, True.intro⟩, step55782⟩, step55783⟩, True.intro⟩, True.intro⟩, step55784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55785 : Forces 14 118 12 [1,3,0,9,0,7,0,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55786 : Forces 14 118 12 [1,3,11,9,0,7,0,0,5,0,10,6,2] [] Required := by
  refine priced 9 [(2,p 0x2e5a924d11ce61a2948),(1,p 0x14a513447398314a)] ?_
  decide +kernel

theorem step55787 : Forces 14 118 12 [1,3,0,9,11,7,0,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step55788 : Forces 14 118 12 [1,3,0,9,0,7,11,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step55789 : Forces 14 118 12 [1,3,0,9,0,7,0,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step55790 : Forces 14 118 12 [1,3,0,9,0,7,0,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30253 : Forces 14 118 11 [1,3,0,9,0,7,0,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55786⟩, True.intro⟩, step55787⟩, True.intro⟩, step55788⟩, step55789⟩, True.intro⟩, step55790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16401 : Forces 14 118 10 [1,3,0,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30248⟩, True.intro⟩, step30249⟩, True.intro⟩, step30250⟩, step30251⟩, True.intro⟩, step30252⟩, step30253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30254 : Forces 14 118 11 [1,3,0,0,9,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step30255 : Forces 14 118 11 [1,3,10,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(690,p 0x6db35492ea92730939478c41862083102),(1034,p 0x36a94a4933c73982108),(345,p 0x294a2239ce)] ?_
  decide +kernel

theorem step30256 : Forces 14 118 11 [1,3,0,10,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(172,p 0x6db354936a94730939441c834618830c2),(518,p 0x6db35492ea92730939439c834618830c2),(172,p 0x6db35492ea92730839439c834518828c2),(345,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step55791 : Forces 14 118 12 [1,3,0,0,9,7,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step55792 : Forces 14 118 12 [1,3,11,0,9,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941478c41862083102),(227,p 0x36d9aa495290712830941478c41862083102),(1136,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step55793 : Forces 14 118 12 [1,3,0,11,9,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x1b6cd524b9483894184a0a34618830c2),(454,p 0x1b6cd524b9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step55794 : Forces 14 118 12 [1,3,0,0,9,7,10,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55795 : Forces 14 118 12 [1,3,0,0,9,7,10,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step55796 : Forces 14 118 12 [1,3,0,0,9,7,10,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30257 : Forces 14 118 11 [1,3,0,0,9,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55792⟩, step55793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55794⟩, True.intro⟩, step55795⟩, step55796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55797 : Forces 14 118 12 [1,3,0,0,9,7,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step55798 : Forces 14 118 12 [1,3,11,0,9,7,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step55799 : Forces 14 118 12 [1,3,0,11,9,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939449c834618830c2),(416,p 0x36d9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step96126 : Forces 14 118 13 [1,3,0,0,9,7,11,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step96127 : Forces 14 118 13 [1,3,12,0,9,7,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96128 : Forces 14 118 13 [1,3,0,12,9,7,11,10,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step96129 : Forces 14 118 13 [1,3,0,0,9,7,11,10,5,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step96130 : Forces 14 118 13 [1,3,0,0,9,7,11,10,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55800 : Forces 14 118 12 [1,3,0,0,9,7,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96127⟩, step96128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96129⟩, step96130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55801 : Forces 14 118 12 [1,3,0,0,9,7,0,10,5,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step96131 : Forces 14 118 13 [1,3,0,0,9,7,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step96132 : Forces 14 118 13 [1,3,12,0,9,7,0,10,5,0,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96133 : Forces 14 118 13 [1,3,0,12,9,7,0,10,5,0,11,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step96134 : Forces 14 118 13 [1,3,0,0,9,7,12,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step96135 : Forces 14 118 13 [1,3,0,0,9,7,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55802 : Forces 14 118 12 [1,3,0,0,9,7,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96132⟩, step96133⟩, True.intro⟩, True.intro⟩, step96134⟩, True.intro⟩, True.intro⟩, step96135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30258 : Forces 14 118 11 [1,3,0,0,9,7,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55798⟩, step55799⟩, True.intro⟩, True.intro⟩, step55800⟩, True.intro⟩, True.intro⟩, step55801⟩, step55802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55803 : Forces 14 118 12 [1,3,0,0,9,7,0,0,5,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step55804 : Forces 14 118 12 [1,3,11,0,9,7,0,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55805 : Forces 14 118 12 [1,3,0,11,9,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step96136 : Forces 14 118 13 [1,3,0,0,9,7,11,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96137 : Forces 14 118 13 [1,3,12,0,9,7,11,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96138 : Forces 14 118 13 [1,3,0,12,9,7,11,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96139 : Forces 14 118 13 [1,3,0,0,9,7,11,12,5,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step96140 : Forces 14 118 13 [1,3,0,0,9,7,11,0,5,10,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55806 : Forces 14 118 12 [1,3,0,0,9,7,11,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96137⟩, step96138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96139⟩, True.intro⟩, True.intro⟩, step96140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55807 : Forces 14 118 12 [1,3,0,0,9,7,0,11,5,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55808 : Forces 14 118 12 [1,3,0,0,9,7,0,0,5,10,11,6,2] [] Required := by
  refine priced 10002 [(113,p 0x6d528e614728f34618830c2),(440,p 0x5d524e610728f34518828c2),(11,p 0x55320e610728d24418820c2),(599,p 0x55320e60e728d24418820c2),(11,p 0x55120e60e728b24318818c2),(130,p 0x89e39cc1c318818c2),(50,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step30259 : Forces 14 118 11 [1,3,0,0,9,7,0,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step55803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55804⟩, step55805⟩, True.intro⟩, True.intro⟩, step55806⟩, step55807⟩, True.intro⟩, True.intro⟩, step55808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30260 : Forces 14 118 11 [1,3,0,0,9,7,0,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step16402 : Forces 14 118 10 [1,3,0,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30255⟩, step30256⟩, True.intro⟩, True.intro⟩, step30257⟩, step30258⟩, True.intro⟩, step30259⟩, step30260⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
