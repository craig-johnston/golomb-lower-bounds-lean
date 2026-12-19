import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39170 : Forces 14 118 11 [1,6,0,0,0,8,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step74682 : Forces 14 118 12 [1,6,10,0,0,8,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step155180 : Forces 14 118 14 [1,6,10,11,0,8,4,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155181 : Forces 14 118 14 [1,6,10,11,13,8,4,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step155182 : Forces 14 118 14 [1,6,10,11,0,8,4,13,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step170945 : Forces 14 118 15 [1,6,10,11,0,8,4,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170946 : Forces 14 118 15 [1,6,10,11,14,8,4,0,9,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step170947 : Forces 14 118 15 [1,6,10,11,0,8,4,14,9,13,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step170948 : Forces 14 118 15 [1,6,10,11,0,8,4,0,9,13,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155183 : Forces 14 118 14 [1,6,10,11,0,8,4,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170946⟩, True.intro⟩, True.intro⟩, step170947⟩, True.intro⟩, True.intro⟩, step170948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155184 : Forces 14 118 14 [1,6,10,11,0,8,4,0,9,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122207 : Forces 14 118 13 [1,6,10,11,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step155180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155181⟩, True.intro⟩, True.intro⟩, step155182⟩, True.intro⟩, step155183⟩, step155184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74683 : Forces 14 118 12 [1,6,10,11,0,8,4,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122207
  decide +kernel

theorem step155185 : Forces 14 118 14 [1,6,10,0,11,8,4,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step155186 : Forces 14 118 14 [1,6,10,13,11,8,4,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155187 : Forces 14 118 14 [1,6,10,0,11,8,4,13,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step170949 : Forces 14 118 15 [1,6,10,0,11,8,4,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170950 : Forces 14 118 15 [1,6,10,14,11,8,4,0,9,13,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a),(834,p 0x356b26420e)] ?_
  decide +kernel

theorem step170951 : Forces 14 118 15 [1,6,10,0,11,8,4,14,9,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step170952 : Forces 14 118 15 [1,6,10,0,11,8,4,0,9,13,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step155188 : Forces 14 118 14 [1,6,10,0,11,8,4,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170951⟩, True.intro⟩, True.intro⟩, step170952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155189 : Forces 14 118 14 [1,6,10,0,11,8,4,0,9,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122208 : Forces 14 118 13 [1,6,10,0,11,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step155185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155187⟩, True.intro⟩, step155188⟩, step155189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74684 : Forces 14 118 12 [1,6,10,0,11,8,4,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122208
  decide +kernel

theorem step74685 : Forces 14 118 12 [1,6,10,0,0,8,4,11,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x17294a162108)] ?_
  decide +kernel

theorem step155190 : Forces 14 118 14 [1,6,10,0,0,8,4,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170953 : Forces 14 118 15 [1,6,10,13,0,8,4,0,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step179408 : Forces 14 118 16 [1,6,10,13,14,8,4,0,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step179409 : Forces 14 118 16 [1,6,10,13,14,8,4,15,9,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step179410 : Forces 14 118 16 [1,6,10,13,14,8,4,0,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170954 : Forces 14 118 15 [1,6,10,13,14,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step179408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179409⟩, True.intro⟩, True.intro⟩, step179410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170955 : Forces 14 118 15 [1,6,10,13,0,8,4,14,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step170956 : Forces 14 118 15 [1,6,10,13,0,8,4,0,9,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155191 : Forces 14 118 14 [1,6,10,13,0,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step170953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170954⟩, True.intro⟩, True.intro⟩, step170955⟩, True.intro⟩, True.intro⟩, step170956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170957 : Forces 14 118 15 [1,6,10,0,13,8,4,0,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179411 : Forces 14 118 16 [1,6,10,14,13,8,4,0,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step179412 : Forces 14 118 16 [1,6,10,14,13,8,4,15,9,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step179413 : Forces 14 118 16 [1,6,10,14,13,8,4,0,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170958 : Forces 14 118 15 [1,6,10,14,13,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step179411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179412⟩, True.intro⟩, True.intro⟩, step179413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179414 : Forces 14 118 16 [1,6,10,0,13,8,4,14,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179415 : Forces 14 118 16 [1,6,10,15,13,8,4,14,9,11,0,3,2] [] Required := by
  refine collision 2 5 6 10 38 ?_
  decide +kernel

theorem step179416 : Forces 14 118 16 [1,6,10,0,13,8,4,14,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170959 : Forces 14 118 15 [1,6,10,0,13,8,4,14,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step179414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170960 : Forces 14 118 15 [1,6,10,0,13,8,4,0,9,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155192 : Forces 14 118 14 [1,6,10,0,13,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step170957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170959⟩, True.intro⟩, True.intro⟩, step170960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155193 : Forces 14 118 14 [1,6,10,0,0,8,4,13,9,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step155194 : Forces 14 118 14 [1,6,10,0,0,8,4,0,9,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122209 : Forces 14 118 13 [1,6,10,0,0,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step155190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155191⟩, step155192⟩, True.intro⟩, True.intro⟩, step155193⟩, True.intro⟩, True.intro⟩, step155194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74686 : Forces 14 118 12 [1,6,10,0,0,8,4,0,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122209
  decide +kernel

theorem step74687 : Forces 14 118 12 [1,6,10,0,0,8,4,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39171 : Forces 14 118 11 [1,6,10,0,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74683⟩, step74684⟩, True.intro⟩, True.intro⟩, step74685⟩, True.intro⟩, step74686⟩, step74687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74688 : Forces 14 118 12 [1,6,0,10,0,8,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155195 : Forces 14 118 14 [1,6,11,10,0,8,4,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step155196 : Forces 14 118 14 [1,6,11,10,13,8,4,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step155197 : Forces 14 118 14 [1,6,11,10,0,8,4,13,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step170961 : Forces 14 118 15 [1,6,11,10,0,8,4,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170962 : Forces 14 118 15 [1,6,11,10,14,8,4,0,9,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step170963 : Forces 14 118 15 [1,6,11,10,0,8,4,14,9,13,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step170964 : Forces 14 118 15 [1,6,11,10,0,8,4,0,9,13,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155198 : Forces 14 118 14 [1,6,11,10,0,8,4,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170962⟩, True.intro⟩, True.intro⟩, step170963⟩, True.intro⟩, True.intro⟩, step170964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155199 : Forces 14 118 14 [1,6,11,10,0,8,4,0,9,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122210 : Forces 14 118 13 [1,6,11,10,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step155195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155196⟩, True.intro⟩, True.intro⟩, step155197⟩, True.intro⟩, step155198⟩, step155199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74689 : Forces 14 118 12 [1,6,11,10,0,8,4,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122210
  decide +kernel

theorem step155200 : Forces 14 118 14 [1,6,0,10,11,8,4,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step155201 : Forces 14 118 14 [1,6,13,10,11,8,4,0,9,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155202 : Forces 14 118 14 [1,6,0,10,11,8,4,13,9,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36d9aa48a520528e2c518828c2),(357,p 0xdb2529224418820c2),(358,p 0xdb2529224318818c2)] ?_
  decide +kernel

theorem step155203 : Forces 14 118 14 [1,6,0,10,11,8,4,0,9,13,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step170965 : Forces 14 118 15 [1,6,0,10,11,8,4,0,9,0,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step170966 : Forces 14 118 15 [1,6,14,10,11,8,4,0,9,0,13,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step170967 : Forces 14 118 15 [1,6,0,10,11,8,4,14,9,0,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step170968 : Forces 14 118 15 [1,6,0,10,11,8,4,0,9,14,13,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155204 : Forces 14 118 14 [1,6,0,10,11,8,4,0,9,0,13,3,2] [] Required := by
  refine splitGap ?_ step170965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170967⟩, True.intro⟩, step170968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122211 : Forces 14 118 13 [1,6,0,10,11,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step155200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155202⟩, True.intro⟩, step155203⟩, step155204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74690 : Forces 14 118 12 [1,6,0,10,11,8,4,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122211
  decide +kernel

theorem step74691 : Forces 14 118 12 [1,6,0,10,0,8,4,11,9,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x1b6cb524529029472239482c418820c2),(345,p 0xdb65a92294822394824418820c2),(689,p 0xdb6529229481e314824418820c2),(345,p 0x6d529491e294824318818c2)] ?_
  decide +kernel

theorem step155205 : Forces 14 118 14 [1,6,0,10,0,8,4,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155206 : Forces 14 118 14 [1,6,13,10,0,8,4,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step155207 : Forces 14 118 14 [1,6,0,10,13,8,4,0,9,11,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step155208 : Forces 14 118 14 [1,6,0,10,0,8,4,13,9,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step155209 : Forces 14 118 14 [1,6,0,10,0,8,4,0,9,11,13,3,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step122212 : Forces 14 118 13 [1,6,0,10,0,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step155205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155206⟩, True.intro⟩, step155207⟩, True.intro⟩, True.intro⟩, step155208⟩, True.intro⟩, True.intro⟩, step155209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74692 : Forces 14 118 12 [1,6,0,10,0,8,4,0,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122212
  decide +kernel

theorem step155210 : Forces 14 118 14 [1,6,0,10,0,8,4,0,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155211 : Forces 14 118 14 [1,6,13,10,0,8,4,0,9,0,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step179417 : Forces 14 118 16 [1,6,0,10,13,8,4,0,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179418 : Forces 14 118 16 [1,6,15,10,13,8,4,0,9,0,11,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step186093 : Forces 14 118 18 [1,6,0,10,13,8,4,15,9,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186094 : Forces 14 118 18 [1,6,17,10,13,8,4,15,9,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 24 ?_
  decide +kernel

theorem step186095 : Forces 14 118 18 [1,6,0,10,13,8,4,15,9,17,11,3,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step184192 : Forces 14 118 17 [1,6,0,10,13,8,4,15,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step186093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179419 : Forces 14 118 16 [1,6,0,10,13,8,4,15,9,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184192
  decide +kernel

theorem step179420 : Forces 14 118 16 [1,6,0,10,13,8,4,0,9,15,11,3,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step170969 : Forces 14 118 15 [1,6,0,10,13,8,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step179417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179419⟩, True.intro⟩, step179420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155212 : Forces 14 118 14 [1,6,0,10,13,8,4,0,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170969
  decide +kernel

theorem step155213 : Forces 14 118 14 [1,6,0,10,0,8,4,13,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step155214 : Forces 14 118 14 [1,6,0,10,0,8,4,0,9,13,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step122213 : Forces 14 118 13 [1,6,0,10,0,8,4,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step155210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155211⟩, True.intro⟩, step155212⟩, True.intro⟩, True.intro⟩, step155213⟩, True.intro⟩, step155214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74693 : Forces 14 118 12 [1,6,0,10,0,8,4,0,9,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step122213
  decide +kernel

theorem step39172 : Forces 14 118 11 [1,6,0,10,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74689⟩, True.intro⟩, step74690⟩, True.intro⟩, True.intro⟩, step74691⟩, True.intro⟩, step74692⟩, step74693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74694 : Forces 14 118 12 [1,6,0,0,10,8,4,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step74695 : Forces 14 118 12 [1,6,11,0,10,8,4,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step155215 : Forces 14 118 14 [1,6,0,11,10,8,4,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step155216 : Forces 14 118 14 [1,6,13,11,10,8,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(376,p 0x1b6cd524b948389418420a),(422,p 0x1b6cc524a948389418420a),(94,p 0xdb65a924c941c420c),(235,p 0xdb252924c941c420c),(141,p 0xdae52924c841c420c),(47,p 0x1b294a26420e),(93,p 0x6ca5284210),(47,p 0x5ad6)] ?_
  decide +kernel

theorem step155217 : Forces 14 118 14 [1,6,0,11,10,8,4,13,9,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step155218 : Forces 14 118 14 [1,6,0,11,10,8,4,0,9,13,0,3,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step155219 : Forces 14 118 14 [1,6,0,11,10,8,4,0,9,0,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step122214 : Forces 14 118 13 [1,6,0,11,10,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step155215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155217⟩, True.intro⟩, step155218⟩, step155219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74696 : Forces 14 118 12 [1,6,0,11,10,8,4,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122214
  decide +kernel

theorem step74697 : Forces 14 118 12 [1,6,0,0,10,8,4,11,9,0,0,3,2] [] Required := by
  refine priced 10002 [(152,p 0x1b6cd5245a90294714a3113c618828c2),(303,p 0xdb65a92294814a38f24418820c2),(757,p 0x6db294914a40d24418820c2),(606,p 0x36a94a4891c318818c2)] ?_
  decide +kernel

theorem step155220 : Forces 14 118 14 [1,6,0,0,10,8,4,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step155221 : Forces 14 118 14 [1,6,13,0,10,8,4,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step155222 : Forces 14 118 14 [1,6,0,13,10,8,4,0,9,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step155223 : Forces 14 118 14 [1,6,0,0,10,8,4,13,9,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step155224 : Forces 14 118 14 [1,6,0,0,10,8,4,0,9,11,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step122215 : Forces 14 118 13 [1,6,0,0,10,8,4,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step155220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155221⟩, step155222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155223⟩, True.intro⟩, True.intro⟩, step155224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74698 : Forces 14 118 12 [1,6,0,0,10,8,4,0,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122215
  decide +kernel

theorem step74699 : Forces 14 118 12 [1,6,0,0,10,8,4,0,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step39173 : Forces 14 118 11 [1,6,0,0,10,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step74694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74695⟩, step74696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74697⟩, True.intro⟩, step74698⟩, step74699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39174 : Forces 14 118 11 [1,6,0,0,0,8,4,10,9,0,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0x36d9aa48a520528e44f24418820c2),(555,p 0x36d94a48a520528e44d24418820c2),(278,p 0x1b6ca52452903cd24418820c2),(833,p 0xdaa52923cb24318818c2)] ?_
  decide +kernel

theorem step74700 : Forces 14 118 12 [1,6,0,0,0,8,4,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step155225 : Forces 14 118 14 [1,6,11,0,0,8,4,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170970 : Forces 14 118 15 [1,6,11,13,0,8,4,0,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step179421 : Forces 14 118 16 [1,6,11,13,14,8,4,0,9,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step179422 : Forces 14 118 16 [1,6,11,13,14,8,4,15,9,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step179423 : Forces 14 118 16 [1,6,11,13,14,8,4,0,9,10,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170971 : Forces 14 118 15 [1,6,11,13,14,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step179421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179422⟩, True.intro⟩, True.intro⟩, step179423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170972 : Forces 14 118 15 [1,6,11,13,0,8,4,14,9,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step170973 : Forces 14 118 15 [1,6,11,13,0,8,4,0,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155226 : Forces 14 118 14 [1,6,11,13,0,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step170970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170971⟩, True.intro⟩, True.intro⟩, step170972⟩, True.intro⟩, True.intro⟩, step170973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170974 : Forces 14 118 15 [1,6,11,0,13,8,4,0,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170975 : Forces 14 118 15 [1,6,11,14,13,8,4,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step170976 : Forces 14 118 15 [1,6,11,0,13,8,4,14,9,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step170977 : Forces 14 118 15 [1,6,11,0,13,8,4,0,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155227 : Forces 14 118 14 [1,6,11,0,13,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step170974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170976⟩, True.intro⟩, True.intro⟩, step170977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155228 : Forces 14 118 14 [1,6,11,0,0,8,4,13,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155229 : Forces 14 118 14 [1,6,11,0,0,8,4,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122216 : Forces 14 118 13 [1,6,11,0,0,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step155225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155226⟩, step155227⟩, True.intro⟩, True.intro⟩, step155228⟩, True.intro⟩, True.intro⟩, step155229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74701 : Forces 14 118 12 [1,6,11,0,0,8,4,0,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122216
  decide +kernel

theorem step155230 : Forces 14 118 14 [1,6,0,11,0,8,4,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155231 : Forces 14 118 14 [1,6,13,11,0,8,4,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step155232 : Forces 14 118 14 [1,6,0,11,13,8,4,0,9,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step155233 : Forces 14 118 14 [1,6,0,11,0,8,4,13,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step155234 : Forces 14 118 14 [1,6,0,11,0,8,4,0,9,10,13,3,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step122217 : Forces 14 118 13 [1,6,0,11,0,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step155230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155231⟩, True.intro⟩, step155232⟩, True.intro⟩, True.intro⟩, step155233⟩, True.intro⟩, True.intro⟩, step155234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74702 : Forces 14 118 12 [1,6,0,11,0,8,4,0,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122217
  decide +kernel

theorem step74703 : Forces 14 118 12 [1,6,0,0,11,8,4,0,9,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step74704 : Forces 14 118 12 [1,6,0,0,0,8,4,11,9,10,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step74705 : Forces 14 118 12 [1,6,0,0,0,8,4,0,9,10,11,3,2] [] Required := by
  refine priced 25 [(2,p 0x54941c4a0c44f34418820c2),(1,p 0x4c941c4a0c3cd24418820c2),(1,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step39175 : Forces 14 118 11 [1,6,0,0,0,8,4,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step74700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74701⟩, step74702⟩, step74703⟩, True.intro⟩, True.intro⟩, step74704⟩, True.intro⟩, True.intro⟩, step74705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39176 : Forces 14 118 11 [1,6,0,0,0,8,4,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842059218c6)] ?_
  decide +kernel

theorem step21049 : Forces 14 118 10 [1,6,0,0,0,8,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step39170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39171⟩, step39172⟩, step39173⟩, True.intro⟩, True.intro⟩, step39174⟩, True.intro⟩, step39175⟩, step39176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39177 : Forces 14 118 11 [1,6,0,0,0,8,4,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step74706 : Forces 14 118 12 [1,6,10,0,0,8,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step155235 : Forces 14 118 14 [1,6,10,11,0,8,4,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step155236 : Forces 14 118 14 [1,6,10,11,13,8,4,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step155237 : Forces 14 118 14 [1,6,10,11,0,8,4,13,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step170978 : Forces 14 118 15 [1,6,10,11,0,8,4,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170979 : Forces 14 118 15 [1,6,10,11,14,8,4,0,13,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step170980 : Forces 14 118 15 [1,6,10,11,0,8,4,14,13,9,0,3,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step170981 : Forces 14 118 15 [1,6,10,11,0,8,4,0,13,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155238 : Forces 14 118 14 [1,6,10,11,0,8,4,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170979⟩, True.intro⟩, True.intro⟩, step170980⟩, True.intro⟩, True.intro⟩, step170981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155239 : Forces 14 118 14 [1,6,10,11,0,8,4,0,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122218 : Forces 14 118 13 [1,6,10,11,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155236⟩, True.intro⟩, True.intro⟩, step155237⟩, step155238⟩, True.intro⟩, step155239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74707 : Forces 14 118 12 [1,6,10,11,0,8,4,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122218
  decide +kernel

theorem step155240 : Forces 14 118 14 [1,6,10,0,11,8,4,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step155241 : Forces 14 118 14 [1,6,10,13,11,8,4,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step155242 : Forces 14 118 14 [1,6,10,0,11,8,4,13,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step170982 : Forces 14 118 15 [1,6,10,0,11,8,4,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step170983 : Forces 14 118 15 [1,6,10,14,11,8,4,0,13,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step179424 : Forces 14 118 16 [1,6,10,0,11,8,4,14,13,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179425 : Forces 14 118 16 [1,6,10,15,11,8,4,14,13,9,0,3,2] [] Required := by
  refine collision 2 5 7 10 36 ?_
  decide +kernel

theorem step179426 : Forces 14 118 16 [1,6,10,0,11,8,4,14,13,9,15,3,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step170984 : Forces 14 118 15 [1,6,10,0,11,8,4,14,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step179424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170985 : Forces 14 118 15 [1,6,10,0,11,8,4,0,13,9,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step155243 : Forces 14 118 14 [1,6,10,0,11,8,4,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170984⟩, True.intro⟩, True.intro⟩, step170985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155244 : Forces 14 118 14 [1,6,10,0,11,8,4,0,0,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122219 : Forces 14 118 13 [1,6,10,0,11,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155242⟩, step155243⟩, True.intro⟩, step155244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74708 : Forces 14 118 12 [1,6,10,0,11,8,4,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122219
  decide +kernel

theorem step74709 : Forces 14 118 12 [1,6,10,0,0,8,4,11,0,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step155245 : Forces 14 118 14 [1,6,10,0,0,8,4,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170986 : Forces 14 118 15 [1,6,10,13,0,8,4,0,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step179427 : Forces 14 118 16 [1,6,10,13,14,8,4,0,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step179428 : Forces 14 118 16 [1,6,10,13,14,8,4,15,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step179429 : Forces 14 118 16 [1,6,10,13,14,8,4,0,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170987 : Forces 14 118 15 [1,6,10,13,14,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step179427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179428⟩, True.intro⟩, True.intro⟩, step179429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170988 : Forces 14 118 15 [1,6,10,13,0,8,4,14,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step170989 : Forces 14 118 15 [1,6,10,13,0,8,4,0,11,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155246 : Forces 14 118 14 [1,6,10,13,0,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step170986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170987⟩, True.intro⟩, True.intro⟩, step170988⟩, True.intro⟩, True.intro⟩, step170989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170990 : Forces 14 118 15 [1,6,10,0,13,8,4,0,11,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step179430 : Forces 14 118 16 [1,6,10,14,13,8,4,0,11,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step179431 : Forces 14 118 16 [1,6,10,14,13,8,4,15,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step179432 : Forces 14 118 16 [1,6,10,14,13,8,4,0,11,9,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170991 : Forces 14 118 15 [1,6,10,14,13,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step179430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179431⟩, True.intro⟩, True.intro⟩, step179432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170992 : Forces 14 118 15 [1,6,10,0,13,8,4,14,11,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step170993 : Forces 14 118 15 [1,6,10,0,13,8,4,0,11,9,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155247 : Forces 14 118 14 [1,6,10,0,13,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step170990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170992⟩, True.intro⟩, True.intro⟩, step170993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155248 : Forces 14 118 14 [1,6,10,0,0,8,4,13,11,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step155249 : Forces 14 118 14 [1,6,10,0,0,8,4,0,11,9,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122220 : Forces 14 118 13 [1,6,10,0,0,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step155245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155246⟩, step155247⟩, True.intro⟩, True.intro⟩, step155248⟩, True.intro⟩, True.intro⟩, step155249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74710 : Forces 14 118 12 [1,6,10,0,0,8,4,0,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122220
  decide +kernel

theorem step74711 : Forces 14 118 12 [1,6,10,0,0,8,4,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39178 : Forces 14 118 11 [1,6,10,0,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74707⟩, step74708⟩, True.intro⟩, True.intro⟩, step74709⟩, step74710⟩, True.intro⟩, step74711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74712 : Forces 14 118 12 [1,6,0,10,0,8,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155250 : Forces 14 118 14 [1,6,11,10,0,8,4,0,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step155251 : Forces 14 118 14 [1,6,11,10,13,8,4,0,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step155252 : Forces 14 118 14 [1,6,11,10,0,8,4,13,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step170994 : Forces 14 118 15 [1,6,11,10,0,8,4,0,13,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170995 : Forces 14 118 15 [1,6,11,10,14,8,4,0,13,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step170996 : Forces 14 118 15 [1,6,11,10,0,8,4,14,13,9,0,3,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step170997 : Forces 14 118 15 [1,6,11,10,0,8,4,0,13,9,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155253 : Forces 14 118 14 [1,6,11,10,0,8,4,0,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step170994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170995⟩, True.intro⟩, True.intro⟩, step170996⟩, True.intro⟩, True.intro⟩, step170997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155254 : Forces 14 118 14 [1,6,11,10,0,8,4,0,0,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122221 : Forces 14 118 13 [1,6,11,10,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step155250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155251⟩, True.intro⟩, True.intro⟩, step155252⟩, step155253⟩, True.intro⟩, step155254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74713 : Forces 14 118 12 [1,6,11,10,0,8,4,0,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122221
  decide +kernel

theorem step74714 : Forces 14 118 12 [1,6,0,10,11,8,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step74715 : Forces 14 118 12 [1,6,0,10,0,8,4,11,0,9,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step155255 : Forces 14 118 14 [1,6,0,10,0,8,4,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155256 : Forces 14 118 14 [1,6,13,10,0,8,4,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step155257 : Forces 14 118 14 [1,6,0,10,13,8,4,0,11,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step155258 : Forces 14 118 14 [1,6,0,10,0,8,4,13,11,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step155259 : Forces 14 118 14 [1,6,0,10,0,8,4,0,11,9,13,3,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step122222 : Forces 14 118 13 [1,6,0,10,0,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step155255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155256⟩, True.intro⟩, step155257⟩, True.intro⟩, True.intro⟩, step155258⟩, True.intro⟩, True.intro⟩, step155259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74716 : Forces 14 118 12 [1,6,0,10,0,8,4,0,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122222
  decide +kernel

theorem step74717 : Forces 14 118 12 [1,6,0,10,0,8,4,0,0,9,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0xdaa4a0e25062239482c418820c2),(140,p 0xdaa4a0e21061e394824418820c2),(282,p 0xbaa4a0e21061e314824418820c2),(282,p 0xaaa4a0e21061e314824418820c2),(141,p 0xaa64a0e21061e314824418820c2),(281,p 0xaa6420e21061e314824318818c2),(282,p 0x1544841c394a1c318818c2)] ?_
  decide +kernel

theorem step39179 : Forces 14 118 11 [1,6,0,10,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74713⟩, True.intro⟩, step74714⟩, True.intro⟩, True.intro⟩, step74715⟩, step74716⟩, True.intro⟩, step74717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74718 : Forces 14 118 12 [1,6,0,0,10,8,4,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step74719 : Forces 14 118 12 [1,6,11,0,10,8,4,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step74720 : Forces 14 118 12 [1,6,0,11,10,8,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b356a36a948389418420a34518828c2),(208,p 0x1b356a36a948389418420a2c418820c2),(625,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step74721 : Forces 14 118 12 [1,6,0,0,10,8,4,11,0,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step155260 : Forces 14 118 14 [1,6,0,0,10,8,4,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step155261 : Forces 14 118 14 [1,6,13,0,10,8,4,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step155262 : Forces 14 118 14 [1,6,0,13,10,8,4,0,11,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step155263 : Forces 14 118 14 [1,6,0,0,10,8,4,13,11,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b40f34518828c2),(527,p 0x1b356a1ab48f2c418820c2)] ?_
  decide +kernel

theorem step155264 : Forces 14 118 14 [1,6,0,0,10,8,4,0,11,9,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step122223 : Forces 14 118 13 [1,6,0,0,10,8,4,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step155260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155261⟩, step155262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155263⟩, True.intro⟩, True.intro⟩, step155264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74722 : Forces 14 118 12 [1,6,0,0,10,8,4,0,11,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122223
  decide +kernel

theorem step74723 : Forces 14 118 12 [1,6,0,0,10,8,4,0,0,9,11,3,2] [] Required := by
  refine priced 10001 [(423,p 0xdaa4a0e250610828f2c418820c2),(140,p 0x6d5250710830f24418820c2),(282,p 0x5d5250710830d24418820c2),(282,p 0x555250710830d24418820c2),(141,p 0x553250710830d24418820c2),(281,p 0x553210710830d24318818c2),(282,p 0x2a89083891c318818c2)] ?_
  decide +kernel

theorem step39180 : Forces 14 118 11 [1,6,0,0,10,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step74718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74719⟩, step74720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74721⟩, step74722⟩, True.intro⟩, step74723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39181 : Forces 14 118 11 [1,6,0,0,0,8,4,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step74724 : Forces 14 118 12 [1,6,0,0,0,8,4,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step155265 : Forces 14 118 14 [1,6,11,0,0,8,4,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170998 : Forces 14 118 15 [1,6,11,13,0,8,4,0,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step179433 : Forces 14 118 16 [1,6,11,13,14,8,4,0,10,9,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step179434 : Forces 14 118 16 [1,6,11,13,14,8,4,15,10,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step179435 : Forces 14 118 16 [1,6,11,13,14,8,4,0,10,9,15,3,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step170999 : Forces 14 118 15 [1,6,11,13,14,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step179433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179434⟩, True.intro⟩, True.intro⟩, step179435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171000 : Forces 14 118 15 [1,6,11,13,0,8,4,14,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step171001 : Forces 14 118 15 [1,6,11,13,0,8,4,0,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155266 : Forces 14 118 14 [1,6,11,13,0,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step170998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170999⟩, True.intro⟩, True.intro⟩, step171000⟩, True.intro⟩, True.intro⟩, step171001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171002 : Forces 14 118 15 [1,6,11,0,13,8,4,0,10,9,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step171003 : Forces 14 118 15 [1,6,11,14,13,8,4,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step171004 : Forces 14 118 15 [1,6,11,0,13,8,4,14,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171005 : Forces 14 118 15 [1,6,11,0,13,8,4,0,10,9,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step155267 : Forces 14 118 14 [1,6,11,0,13,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step171002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171004⟩, True.intro⟩, True.intro⟩, step171005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155268 : Forces 14 118 14 [1,6,11,0,0,8,4,13,10,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155269 : Forces 14 118 14 [1,6,11,0,0,8,4,0,10,9,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122224 : Forces 14 118 13 [1,6,11,0,0,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step155265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155266⟩, step155267⟩, True.intro⟩, True.intro⟩, step155268⟩, True.intro⟩, True.intro⟩, step155269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74725 : Forces 14 118 12 [1,6,11,0,0,8,4,0,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122224
  decide +kernel

theorem step155270 : Forces 14 118 14 [1,6,0,11,0,8,4,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step155271 : Forces 14 118 14 [1,6,13,11,0,8,4,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step155272 : Forces 14 118 14 [1,6,0,11,13,8,4,0,10,9,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step155273 : Forces 14 118 14 [1,6,0,11,0,8,4,13,10,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step155274 : Forces 14 118 14 [1,6,0,11,0,8,4,0,10,9,13,3,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e39482c418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step122225 : Forces 14 118 13 [1,6,0,11,0,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step155270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155271⟩, True.intro⟩, step155272⟩, True.intro⟩, True.intro⟩, step155273⟩, True.intro⟩, True.intro⟩, step155274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74726 : Forces 14 118 12 [1,6,0,11,0,8,4,0,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step122225
  decide +kernel

theorem step74727 : Forces 14 118 12 [1,6,0,0,11,8,4,0,10,9,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step74728 : Forces 14 118 12 [1,6,0,0,0,8,4,11,10,9,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x6cd5a85ad244f2c418820c2),(526,p 0x6cd5a85ad244f24418820c2),(264,p 0x366ad444f24418820c2),(263,p 0x366ad43cd24418820c2),(263,p 0x3662d43cb24318818c2)] ?_
  decide +kernel

theorem step74729 : Forces 14 118 12 [1,6,0,0,0,8,4,0,10,9,11,3,2] [] Required := by
  refine priced 25 [(2,p 0x54941c4a0c44f34418820c2),(1,p 0x4c941c4a0c3cd24418820c2),(1,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step39182 : Forces 14 118 11 [1,6,0,0,0,8,4,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step74724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74725⟩, step74726⟩, step74727⟩, True.intro⟩, True.intro⟩, step74728⟩, True.intro⟩, True.intro⟩, step74729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39183 : Forces 14 118 11 [1,6,0,0,0,8,4,0,0,9,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b5ca41c4a0c44f24418820c2),(1,p 0x1554941c420c3cd24418820c2),(2,p 0xaa2420e3cb24318818c2)] ?_
  decide +kernel

theorem step21050 : Forces 14 118 10 [1,6,0,0,0,8,4,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step39177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39178⟩, step39179⟩, step39180⟩, True.intro⟩, True.intro⟩, step39181⟩, step39182⟩, True.intro⟩, step39183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21051 : Forces 14 118 10 [1,6,0,0,0,8,4,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

end Pure14L118
