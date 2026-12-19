import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39226 : Forces 14 118 11 [1,6,0,9,0,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step74838 : Forces 14 118 12 [1,6,10,9,0,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4d11ca40c51852882942),(2,p 0xdb6529254941c89e3148),(2,p 0xd94a51321071e314a)] ?_
  decide +kernel

theorem step74839 : Forces 14 118 12 [1,6,10,9,11,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0xdb66a9254a41c99062873103186),(385,p 0x36c94a49325071e398a),(384,p 0xdaa52924c941c398c)] ?_
  decide +kernel

theorem step122278 : Forces 14 118 13 [1,6,10,9,0,11,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step122279 : Forces 14 118 13 [1,6,10,9,12,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step122280 : Forces 14 118 13 [1,6,10,9,0,11,4,12,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step155376 : Forces 14 118 14 [1,6,10,9,0,11,4,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step155377 : Forces 14 118 14 [1,6,10,9,13,11,4,0,8,12,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xd9ab50d5a4a94838a418420a),(312,p 0x6cd5a86ad254a41c4a0c),(625,p 0x6cd5a85ad254941c4a0c)] ?_
  decide +kernel

theorem step155378 : Forces 14 118 14 [1,6,10,9,0,11,4,13,8,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step155379 : Forces 14 118 14 [1,6,10,9,0,11,4,0,8,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122281 : Forces 14 118 13 [1,6,10,9,0,11,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step155376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155377⟩, True.intro⟩, True.intro⟩, step155378⟩, True.intro⟩, True.intro⟩, step155379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122282 : Forces 14 118 13 [1,6,10,9,0,11,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74840 : Forces 14 118 12 [1,6,10,9,0,11,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122279⟩, True.intro⟩, True.intro⟩, step122280⟩, True.intro⟩, step122281⟩, step122282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74841 : Forces 14 118 12 [1,6,10,9,0,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step74842 : Forces 14 118 12 [1,6,10,9,0,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step74843 : Forces 14 118 12 [1,6,10,9,0,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39227 : Forces 14 118 11 [1,6,10,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74839⟩, step74840⟩, True.intro⟩, step74841⟩, True.intro⟩, step74842⟩, step74843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74844 : Forces 14 118 12 [1,6,0,9,10,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74845 : Forces 14 118 12 [1,6,11,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0xdb66a9254a41c99062873103186),(385,p 0x36c94a49325071e398a),(384,p 0xdaa52924c941c398c)] ?_
  decide +kernel

theorem step122283 : Forces 14 118 13 [1,6,0,9,10,11,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step122284 : Forces 14 118 13 [1,6,12,9,10,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122285 : Forces 14 118 13 [1,6,0,9,10,11,4,12,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step122286 : Forces 14 118 13 [1,6,0,9,10,11,4,0,8,12,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122287 : Forces 14 118 13 [1,6,0,9,10,11,4,0,8,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74846 : Forces 14 118 12 [1,6,0,9,10,11,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122285⟩, True.intro⟩, step122286⟩, step122287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74847 : Forces 14 118 12 [1,6,0,9,10,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step74848 : Forces 14 118 12 [1,6,0,9,10,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step122288 : Forces 14 118 13 [1,6,0,9,10,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122289 : Forces 14 118 13 [1,6,12,9,10,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step122290 : Forces 14 118 13 [1,6,0,9,10,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122291 : Forces 14 118 13 [1,6,0,9,10,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122292 : Forces 14 118 13 [1,6,0,9,10,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74849 : Forces 14 118 12 [1,6,0,9,10,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step122288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122289⟩, True.intro⟩, True.intro⟩, step122290⟩, True.intro⟩, step122291⟩, True.intro⟩, step122292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39228 : Forces 14 118 11 [1,6,0,9,10,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74845⟩, True.intro⟩, True.intro⟩, step74846⟩, True.intro⟩, step74847⟩, True.intro⟩, step74848⟩, step74849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74850 : Forces 14 118 12 [1,6,0,9,0,10,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122293 : Forces 14 118 13 [1,6,11,9,0,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step122294 : Forces 14 118 13 [1,6,11,9,12,10,4,0,8,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step122295 : Forces 14 118 13 [1,6,11,9,0,10,4,12,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step122296 : Forces 14 118 13 [1,6,11,9,0,10,4,0,8,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step122297 : Forces 14 118 13 [1,6,11,9,0,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74851 : Forces 14 118 12 [1,6,11,9,0,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122294⟩, True.intro⟩, True.intro⟩, step122295⟩, True.intro⟩, step122296⟩, step122297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122298 : Forces 14 118 13 [1,6,0,9,11,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step122299 : Forces 14 118 13 [1,6,12,9,11,10,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step122300 : Forces 14 118 13 [1,6,0,9,11,10,4,12,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122301 : Forces 14 118 13 [1,6,0,9,11,10,4,0,8,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step155380 : Forces 14 118 14 [1,6,0,9,11,10,4,0,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step155381 : Forces 14 118 14 [1,6,13,9,11,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step155382 : Forces 14 118 14 [1,6,0,9,11,10,4,13,8,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155383 : Forces 14 118 14 [1,6,0,9,11,10,4,0,8,13,12,3,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step122302 : Forces 14 118 13 [1,6,0,9,11,10,4,0,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step155380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155382⟩, True.intro⟩, step155383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74852 : Forces 14 118 12 [1,6,0,9,11,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122300⟩, True.intro⟩, step122301⟩, step122302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122303 : Forces 14 118 13 [1,6,0,9,0,10,4,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step122304 : Forces 14 118 13 [1,6,12,9,0,10,4,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step122305 : Forces 14 118 13 [1,6,0,9,12,10,4,11,8,0,0,3,2] [] Required := by
  refine priced 9998 [(526,p 0x6db35491aa40d51c528c3c718838c2),(527,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step122306 : Forces 14 118 13 [1,6,0,9,0,10,4,11,8,12,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step122307 : Forces 14 118 13 [1,6,0,9,0,10,4,11,8,0,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step74853 : Forces 14 118 12 [1,6,0,9,0,10,4,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122304⟩, True.intro⟩, step122305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122306⟩, step122307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122308 : Forces 14 118 13 [1,6,0,9,0,10,4,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step122309 : Forces 14 118 13 [1,6,12,9,0,10,4,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122310 : Forces 14 118 13 [1,6,0,9,12,10,4,0,8,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122311 : Forces 14 118 13 [1,6,0,9,0,10,4,12,8,11,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step122312 : Forces 14 118 13 [1,6,0,9,0,10,4,0,8,11,12,3,2] [] Required := by
  refine priced 10002 [(476,p 0x2a520e250622394824418820c2),(476,p 0x2a4a0e21061e394824418820c2),(238,p 0x26420e21061e394824418820c2),(477,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step74854 : Forces 14 118 12 [1,6,0,9,0,10,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step122308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122309⟩, True.intro⟩, step122310⟩, True.intro⟩, True.intro⟩, step122311⟩, True.intro⟩, True.intro⟩, step122312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74855 : Forces 14 118 12 [1,6,0,9,0,10,4,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39229 : Forces 14 118 11 [1,6,0,9,0,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74851⟩, True.intro⟩, step74852⟩, True.intro⟩, True.intro⟩, step74853⟩, True.intro⟩, step74854⟩, step74855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74856 : Forces 14 118 12 [1,6,0,9,0,0,4,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step74857 : Forces 14 118 12 [1,6,11,9,0,0,4,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step122313 : Forces 14 118 13 [1,6,0,9,11,0,4,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step122314 : Forces 14 118 13 [1,6,12,9,11,0,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step122315 : Forces 14 118 13 [1,6,0,9,11,12,4,10,8,0,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x36d9aa48a520528e2c518828c2),(455,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step122316 : Forces 14 118 13 [1,6,0,9,11,0,4,10,8,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step155384 : Forces 14 118 14 [1,6,0,9,11,0,4,10,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155385 : Forces 14 118 14 [1,6,13,9,11,0,4,10,8,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step155386 : Forces 14 118 14 [1,6,0,9,11,13,4,10,8,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155387 : Forces 14 118 14 [1,6,0,9,11,0,4,10,8,13,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step122317 : Forces 14 118 13 [1,6,0,9,11,0,4,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step155384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155385⟩, True.intro⟩, True.intro⟩, step155386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74858 : Forces 14 118 12 [1,6,0,9,11,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122314⟩, True.intro⟩, True.intro⟩, step122315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122316⟩, step122317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122318 : Forces 14 118 13 [1,6,0,9,0,11,4,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step122319 : Forces 14 118 13 [1,6,12,9,0,11,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step122320 : Forces 14 118 13 [1,6,0,9,12,11,4,10,8,0,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x36d9aa48a520528e2c518828c2),(455,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step122321 : Forces 14 118 13 [1,6,0,9,0,11,4,10,8,12,0,3,2] [] Required := by
  refine priced 9997 [(256,p 0x366ad435692239482c418820c2),(513,p 0x1b356a2239482c418820c2),(769,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step122322 : Forces 14 118 13 [1,6,0,9,0,11,4,10,8,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74859 : Forces 14 118 12 [1,6,0,9,0,11,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122319⟩, True.intro⟩, step122320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122321⟩, step122322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74860 : Forces 14 118 12 [1,6,0,9,0,0,4,10,8,11,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step74861 : Forces 14 118 12 [1,6,0,9,0,0,4,10,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39230 : Forces 14 118 11 [1,6,0,9,0,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74857⟩, True.intro⟩, step74858⟩, step74859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74860⟩, step74861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39231 : Forces 14 118 11 [1,6,0,9,0,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step74862 : Forces 14 118 12 [1,6,0,9,0,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step74863 : Forces 14 118 12 [1,6,11,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c941c79e2948)] ?_
  decide +kernel

theorem step122323 : Forces 14 118 13 [1,6,0,9,11,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122324 : Forces 14 118 13 [1,6,12,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine priced 11 [(2,p 0xd94a49325071e398a),(1,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step171059 : Forces 14 118 15 [1,6,0,9,11,12,4,0,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171060 : Forces 14 118 15 [1,6,14,9,11,12,4,0,8,0,10,3,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step186103 : Forces 14 118 18 [1,6,0,9,11,12,4,14,8,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186104 : Forces 14 118 18 [1,6,17,9,11,12,4,14,8,0,10,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step186105 : Forces 14 118 18 [1,6,0,9,11,12,4,14,8,17,10,3,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step184196 : Forces 14 118 17 [1,6,0,9,11,12,4,14,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step186103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179456 : Forces 14 118 16 [1,6,0,9,11,12,4,14,8,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step184196
  decide +kernel

theorem step171061 : Forces 14 118 15 [1,6,0,9,11,12,4,14,8,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179456
  decide +kernel

theorem step171062 : Forces 14 118 15 [1,6,0,9,11,12,4,0,8,14,10,3,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step155388 : Forces 14 118 14 [1,6,0,9,11,12,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step171059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171061⟩, True.intro⟩, step171062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122325 : Forces 14 118 13 [1,6,0,9,11,12,4,0,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155388
  decide +kernel

theorem step122326 : Forces 14 118 13 [1,6,0,9,11,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122327 : Forces 14 118 13 [1,6,0,9,11,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step74864 : Forces 14 118 12 [1,6,0,9,11,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step122323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122324⟩, True.intro⟩, True.intro⟩, step122325⟩, True.intro⟩, step122326⟩, True.intro⟩, step122327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74865 : Forces 14 118 12 [1,6,0,9,0,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step74866 : Forces 14 118 12 [1,6,0,9,0,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step74867 : Forces 14 118 12 [1,6,0,9,0,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step39232 : Forces 14 118 11 [1,6,0,9,0,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step74862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74863⟩, True.intro⟩, step74864⟩, step74865⟩, True.intro⟩, step74866⟩, True.intro⟩, step74867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21062 : Forces 14 118 10 [1,6,0,9,0,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39227⟩, True.intro⟩, step39228⟩, step39229⟩, True.intro⟩, step39230⟩, True.intro⟩, step39231⟩, step39232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39233 : Forces 14 118 11 [1,6,0,0,9,0,4,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step74868 : Forces 14 118 12 [1,6,10,0,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step74869 : Forces 14 118 12 [1,6,10,11,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c83143988),(1,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step122328 : Forces 14 118 13 [1,6,10,0,9,11,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122329 : Forces 14 118 13 [1,6,10,12,9,11,4,0,8,0,0,3,2] [] Required := by
  refine priced 10002 [(270,p 0x1b6cd524a94838a4184a0a),(90,p 0x1b6cd524a948389418420a),(541,p 0x1b6cd524a928389418420a),(631,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step122330 : Forces 14 118 13 [1,6,10,0,9,11,4,12,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122331 : Forces 14 118 13 [1,6,10,0,9,11,4,0,8,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122332 : Forces 14 118 13 [1,6,10,0,9,11,4,0,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74870 : Forces 14 118 12 [1,6,10,0,9,11,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122330⟩, True.intro⟩, step122331⟩, step122332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122333 : Forces 14 118 13 [1,6,10,0,9,0,4,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122334 : Forces 14 118 13 [1,6,10,12,9,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48a520528e4c83143988),(454,p 0x36d96a48a520528e4c83143988),(909,p 0x1b54a524398c)] ?_
  decide +kernel

theorem step122335 : Forces 14 118 13 [1,6,10,0,9,12,4,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step155389 : Forces 14 118 14 [1,6,10,0,9,0,4,11,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155390 : Forces 14 118 14 [1,6,10,13,9,0,4,11,8,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step155391 : Forces 14 118 14 [1,6,10,0,9,13,4,11,8,12,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step155392 : Forces 14 118 14 [1,6,10,0,9,0,4,11,8,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122336 : Forces 14 118 13 [1,6,10,0,9,0,4,11,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step155389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155390⟩, True.intro⟩, step155391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122337 : Forces 14 118 13 [1,6,10,0,9,0,4,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74871 : Forces 14 118 12 [1,6,10,0,9,0,4,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122334⟩, True.intro⟩, step122335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122336⟩, step122337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122338 : Forces 14 118 13 [1,6,10,0,9,0,4,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122339 : Forces 14 118 13 [1,6,10,12,9,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c83143988)] ?_
  decide +kernel

theorem step122340 : Forces 14 118 13 [1,6,10,0,9,12,4,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122341 : Forces 14 118 13 [1,6,10,0,9,0,4,12,8,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step122342 : Forces 14 118 13 [1,6,10,0,9,0,4,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step74872 : Forces 14 118 12 [1,6,10,0,9,0,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step122338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122339⟩, True.intro⟩, step122340⟩, True.intro⟩, step122341⟩, True.intro⟩, True.intro⟩, step122342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74873 : Forces 14 118 12 [1,6,10,0,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39234 : Forces 14 118 11 [1,6,10,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74869⟩, True.intro⟩, step74870⟩, True.intro⟩, step74871⟩, True.intro⟩, step74872⟩, step74873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74874 : Forces 14 118 12 [1,6,0,10,9,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74875 : Forces 14 118 12 [1,6,11,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c83143988),(1,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step122343 : Forces 14 118 13 [1,6,0,10,9,11,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step122344 : Forces 14 118 13 [1,6,12,10,9,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step122345 : Forces 14 118 13 [1,6,0,10,9,11,4,12,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122346 : Forces 14 118 13 [1,6,0,10,9,11,4,0,8,12,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step122347 : Forces 14 118 13 [1,6,0,10,9,11,4,0,8,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74876 : Forces 14 118 12 [1,6,0,10,9,11,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122345⟩, True.intro⟩, step122346⟩, step122347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74877 : Forces 14 118 12 [1,6,0,10,9,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step74878 : Forces 14 118 12 [1,6,0,10,9,0,4,0,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step122348 : Forces 14 118 13 [1,6,0,10,9,0,4,0,8,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122349 : Forces 14 118 13 [1,6,12,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step122350 : Forces 14 118 13 [1,6,0,10,9,12,4,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122351 : Forces 14 118 13 [1,6,0,10,9,0,4,12,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122352 : Forces 14 118 13 [1,6,0,10,9,0,4,0,8,12,11,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74879 : Forces 14 118 12 [1,6,0,10,9,0,4,0,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step122348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122349⟩, True.intro⟩, True.intro⟩, step122350⟩, True.intro⟩, step122351⟩, True.intro⟩, step122352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39235 : Forces 14 118 11 [1,6,0,10,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74875⟩, True.intro⟩, True.intro⟩, step74876⟩, True.intro⟩, step74877⟩, True.intro⟩, step74878⟩, step74879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74880 : Forces 14 118 12 [1,6,0,0,9,10,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step122353 : Forces 14 118 13 [1,6,11,0,9,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step122354 : Forces 14 118 13 [1,6,11,12,9,10,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step122355 : Forces 14 118 13 [1,6,11,0,9,10,4,12,8,0,0,3,2] [] Required := by
  refine priced 9999 [(606,p 0xdb66a92294814a38a51878e41862083102),(1515,p 0x1b54a5242108)] ?_
  decide +kernel

theorem step155393 : Forces 14 118 14 [1,6,11,0,9,10,4,0,8,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155394 : Forces 14 118 14 [1,6,11,13,9,10,4,0,8,12,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab49729071483094144208),(469,p 0xd9ab50d5a4a948389418420a),(469,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step155395 : Forces 14 118 14 [1,6,11,0,9,10,4,13,8,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step155396 : Forces 14 118 14 [1,6,11,0,9,10,4,0,8,12,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122356 : Forces 14 118 13 [1,6,11,0,9,10,4,0,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step155393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155395⟩, True.intro⟩, True.intro⟩, step155396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122357 : Forces 14 118 13 [1,6,11,0,9,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step74881 : Forces 14 118 12 [1,6,11,0,9,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122355⟩, True.intro⟩, step122356⟩, step122357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122358 : Forces 14 118 13 [1,6,0,11,9,10,4,0,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step122359 : Forces 14 118 13 [1,6,12,11,9,10,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step122360 : Forces 14 118 13 [1,6,0,11,9,10,4,12,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122361 : Forces 14 118 13 [1,6,0,11,9,10,4,0,8,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step155397 : Forces 14 118 14 [1,6,0,11,9,10,4,0,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step155398 : Forces 14 118 14 [1,6,13,11,9,10,4,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step155399 : Forces 14 118 14 [1,6,0,11,9,10,4,13,8,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step155400 : Forces 14 118 14 [1,6,0,11,9,10,4,0,8,13,12,3,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step122362 : Forces 14 118 13 [1,6,0,11,9,10,4,0,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step155397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155399⟩, True.intro⟩, step155400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74882 : Forces 14 118 12 [1,6,0,11,9,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122360⟩, True.intro⟩, step122361⟩, step122362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74883 : Forces 14 118 12 [1,6,0,0,9,10,4,11,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step74884 : Forces 14 118 12 [1,6,0,0,9,10,4,0,8,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step74885 : Forces 14 118 12 [1,6,0,0,9,10,4,0,8,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step39236 : Forces 14 118 11 [1,6,0,0,9,10,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74881⟩, step74882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74883⟩, True.intro⟩, step74884⟩, step74885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74886 : Forces 14 118 12 [1,6,0,0,9,0,4,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step74887 : Forces 14 118 12 [1,6,11,0,9,0,4,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step122363 : Forces 14 118 13 [1,6,0,11,9,0,4,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step122364 : Forces 14 118 13 [1,6,12,11,9,0,4,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step122365 : Forces 14 118 13 [1,6,0,11,9,12,4,10,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step122366 : Forces 14 118 13 [1,6,0,11,9,0,4,10,8,12,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step155401 : Forces 14 118 14 [1,6,0,11,9,0,4,10,8,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155402 : Forces 14 118 14 [1,6,13,11,9,0,4,10,8,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step155403 : Forces 14 118 14 [1,6,0,11,9,13,4,10,8,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155404 : Forces 14 118 14 [1,6,0,11,9,0,4,10,8,13,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step122367 : Forces 14 118 13 [1,6,0,11,9,0,4,10,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step155401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155402⟩, True.intro⟩, True.intro⟩, step155403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74888 : Forces 14 118 12 [1,6,0,11,9,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step122363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122364⟩, True.intro⟩, True.intro⟩, step122365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122366⟩, step122367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74889 : Forces 14 118 12 [1,6,0,0,9,11,4,10,8,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x36d9aa48d5206a8e294614a29344718838c2),(3,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step74890 : Forces 14 118 12 [1,6,0,0,9,0,4,10,8,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step74891 : Forces 14 118 12 [1,6,0,0,9,0,4,10,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39237 : Forces 14 118 11 [1,6,0,0,9,0,4,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step74886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74887⟩, step74888⟩, True.intro⟩, step74889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74890⟩, step74891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74892 : Forces 14 118 12 [1,6,0,0,9,0,4,0,8,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step74893 : Forces 14 118 12 [1,6,11,0,9,0,4,0,8,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step74894 : Forces 14 118 12 [1,6,0,11,9,0,4,0,8,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step122368 : Forces 14 118 13 [1,6,0,0,9,11,4,0,8,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step122369 : Forces 14 118 13 [1,6,12,0,9,11,4,0,8,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step122370 : Forces 14 118 13 [1,6,0,12,9,11,4,0,8,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step122371 : Forces 14 118 13 [1,6,0,0,9,11,4,12,8,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step122372 : Forces 14 118 13 [1,6,0,0,9,11,4,0,8,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step74895 : Forces 14 118 12 [1,6,0,0,9,11,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step122368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122369⟩, step122370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122371⟩, True.intro⟩, True.intro⟩, step122372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74896 : Forces 14 118 12 [1,6,0,0,9,0,4,11,8,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(395,p 0xd9ab50d5a4990628f2c518828c2),(132,p 0xd9ab50d5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step74897 : Forces 14 118 12 [1,6,0,0,9,0,4,0,8,10,11,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step39238 : Forces 14 118 11 [1,6,0,0,9,0,4,0,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step74892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74893⟩, step74894⟩, True.intro⟩, step74895⟩, True.intro⟩, step74896⟩, True.intro⟩, True.intro⟩, step74897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74898 : Forces 14 118 12 [1,6,0,0,9,0,4,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122373 : Forces 14 118 13 [1,6,11,0,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step171063 : Forces 14 118 15 [1,6,11,12,9,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step171064 : Forces 14 118 15 [1,6,11,12,9,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step171065 : Forces 14 118 15 [1,6,11,12,9,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171066 : Forces 14 118 15 [1,6,11,12,9,0,4,0,8,14,10,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step155405 : Forces 14 118 14 [1,6,11,12,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step171063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171064⟩, True.intro⟩, step171065⟩, True.intro⟩, step171066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122374 : Forces 14 118 13 [1,6,11,12,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155405
  decide +kernel

theorem step122375 : Forces 14 118 13 [1,6,11,0,9,12,4,0,8,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x529444841c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step122376 : Forces 14 118 13 [1,6,11,0,9,0,4,12,8,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step122377 : Forces 14 118 13 [1,6,11,0,9,0,4,0,8,12,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x2a520e44831468a41852082902),(834,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step74899 : Forces 14 118 12 [1,6,11,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step122373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122374⟩, True.intro⟩, step122375⟩, True.intro⟩, step122376⟩, True.intro⟩, step122377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122378 : Forces 14 118 13 [1,6,0,11,9,0,4,0,8,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171067 : Forces 14 118 15 [1,6,12,11,9,0,4,0,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step171068 : Forces 14 118 15 [1,6,12,11,9,14,4,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step171069 : Forces 14 118 15 [1,6,12,11,9,0,4,14,8,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step171070 : Forces 14 118 15 [1,6,12,11,9,0,4,0,8,14,10,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step155406 : Forces 14 118 14 [1,6,12,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step171067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171068⟩, True.intro⟩, step171069⟩, True.intro⟩, step171070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122379 : Forces 14 118 13 [1,6,12,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155406
  decide +kernel

theorem step171071 : Forces 14 118 15 [1,6,0,11,9,12,4,0,8,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step171072 : Forces 14 118 15 [1,6,14,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step186106 : Forces 14 118 18 [1,6,0,11,9,12,4,14,8,0,10,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186819 : Forces 14 118 20 [1,6,17,11,9,12,4,14,8,0,10,3,2] [19] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186820 : Forces 14 118 20 [1,6,17,11,9,12,4,14,8,19,10,3,2] [] Required := by
  refine collision 1 4 9 13 34 ?_
  decide +kernel

theorem step186690 : Forces 14 118 19 [1,6,17,11,9,12,4,14,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step186819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186107 : Forces 14 118 18 [1,6,17,11,9,12,4,14,8,0,10,3,2] [] Required := by
  refine advance 6 8 ?_ step186690
  decide +kernel

theorem step186108 : Forces 14 118 18 [1,6,0,11,9,12,4,14,8,17,10,3,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step184197 : Forces 14 118 17 [1,6,0,11,9,12,4,14,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step186106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179457 : Forces 14 118 16 [1,6,0,11,9,12,4,14,8,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step184197
  decide +kernel

theorem step171073 : Forces 14 118 15 [1,6,0,11,9,12,4,14,8,0,10,3,2] [] Required := by
  refine advance 10 13 ?_ step179457
  decide +kernel

theorem step171074 : Forces 14 118 15 [1,6,0,11,9,12,4,0,8,14,10,3,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step155407 : Forces 14 118 14 [1,6,0,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step171071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171073⟩, True.intro⟩, step171074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122380 : Forces 14 118 13 [1,6,0,11,9,12,4,0,8,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155407
  decide +kernel

theorem step122381 : Forces 14 118 13 [1,6,0,11,9,0,4,12,8,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step122382 : Forces 14 118 13 [1,6,0,11,9,0,4,0,8,12,10,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step74900 : Forces 14 118 12 [1,6,0,11,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step122378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122379⟩, True.intro⟩, True.intro⟩, step122380⟩, True.intro⟩, step122381⟩, True.intro⟩, step122382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74901 : Forces 14 118 12 [1,6,0,0,9,11,4,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step74902 : Forces 14 118 12 [1,6,0,0,9,0,4,11,8,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step74903 : Forces 14 118 12 [1,6,0,0,9,0,4,0,8,11,10,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step39239 : Forces 14 118 11 [1,6,0,0,9,0,4,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step74898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74899⟩, step74900⟩, True.intro⟩, step74901⟩, True.intro⟩, step74902⟩, True.intro⟩, step74903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21063 : Forces 14 118 10 [1,6,0,0,9,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39234⟩, step39235⟩, True.intro⟩, step39236⟩, True.intro⟩, step39237⟩, True.intro⟩, step39238⟩, step39239⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
