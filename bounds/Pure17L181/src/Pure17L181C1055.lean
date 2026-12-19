import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89714 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,8,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step89715 : Forces 17 181 15 [1,3,14,12,0,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step112272 : Forces 17 181 16 [1,3,0,12,14,0,9,0,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step112273 : Forces 17 181 16 [1,3,15,12,14,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step141953 : Forces 17 181 17 [1,3,0,12,14,15,9,0,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step141954 : Forces 17 181 17 [1,3,16,12,14,15,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x430a0c590628cb2620e2d061482894104206),(46,p 0x2185062c831465931071483094144208),(2,p 0x2185062c7b146592d071483094144208),(78,p 0x10c28316358a32b96838a418420a),(321,p 0x10c28316318a32b948389418420a),(379,p 0x85f318b18c51754941c420c),(81,p 0x85b318b18c51754941c420c),(308,p 0x2164c62cbaa420e),(14,p 0x6cc6309a2420e),(29,p 0x1b318c264210),(754,p 0x318c264210),(224,p 0xc6304210)] ?_
  decide +kernel

theorem step165099 : Forces 17 181 18 [1,3,0,12,14,15,9,16,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165100 : Forces 17 181 18 [1,3,17,12,14,15,9,16,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step165101 : Forces 17 181 18 [1,3,0,12,14,15,9,16,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step165102 : Forces 17 181 18 [1,3,0,12,14,15,9,16,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step165103 : Forces 17 181 18 [1,3,0,12,14,15,9,16,0,8,10,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step141955 : Forces 17 181 17 [1,3,0,12,14,15,9,16,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165101⟩, True.intro⟩, True.intro⟩, step165102⟩, step165103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141956 : Forces 17 181 17 [1,3,0,12,14,15,9,0,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141957 : Forces 17 181 17 [1,3,0,12,14,15,9,0,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step141958 : Forces 17 181 17 [1,3,0,12,14,15,9,0,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112274 : Forces 17 181 16 [1,3,0,12,14,15,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141955⟩, step141956⟩, True.intro⟩, True.intro⟩, step141957⟩, step141958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141959 : Forces 17 181 17 [1,3,0,12,14,0,9,15,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step141960 : Forces 17 181 17 [1,3,16,12,14,0,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step165104 : Forces 17 181 18 [1,3,0,12,14,16,9,15,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165105 : Forces 17 181 18 [1,3,17,12,14,16,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step165106 : Forces 17 181 18 [1,3,0,12,14,16,9,15,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step177363 : Forces 17 181 20 [1,3,0,12,14,16,9,15,0,8,10,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177364 : Forces 17 181 20 [1,3,19,12,14,16,9,15,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step177365 : Forces 17 181 20 [1,3,0,12,14,16,9,15,19,8,10,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step177366 : Forces 17 181 20 [1,3,0,12,14,16,9,15,0,8,10,17,19,6,5,2] [] Required := by
  refine collision 4 6 12 15 30 ?_
  decide +kernel

theorem step174905 : Forces 17 181 19 [1,3,0,12,14,16,9,15,0,8,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165107 : Forces 17 181 18 [1,3,0,12,14,16,9,15,0,8,10,17,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174905
  decide +kernel

theorem step165108 : Forces 17 181 18 [1,3,0,12,14,16,9,15,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step141961 : Forces 17 181 17 [1,3,0,12,14,16,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165106⟩, True.intro⟩, True.intro⟩, step165107⟩, step165108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141962 : Forces 17 181 17 [1,3,0,12,14,0,9,15,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141963 : Forces 17 181 17 [1,3,0,12,14,0,9,15,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step141964 : Forces 17 181 17 [1,3,0,12,14,0,9,15,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e4c831439882c518828c2),(1250,p 0xc98c59525281e318a1c318818c2),(833,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step112275 : Forces 17 181 16 [1,3,0,12,14,0,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141960⟩, True.intro⟩, True.intro⟩, step141961⟩, True.intro⟩, True.intro⟩, step141962⟩, True.intro⟩, True.intro⟩, step141963⟩, step141964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141965 : Forces 17 181 17 [1,3,0,12,14,0,9,0,15,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step141966 : Forces 17 181 17 [1,3,16,12,14,0,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ec98c59321071e318a)] ?_
  decide +kernel

theorem step165109 : Forces 17 181 18 [1,3,0,12,14,16,9,0,15,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step165110 : Forces 17 181 18 [1,3,17,12,14,16,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step165111 : Forces 17 181 18 [1,3,0,12,14,16,9,17,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step177367 : Forces 17 181 20 [1,3,0,12,14,16,9,0,15,8,10,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177368 : Forces 17 181 20 [1,3,19,12,14,16,9,0,15,8,10,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step177369 : Forces 17 181 20 [1,3,0,12,14,16,9,19,15,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step177370 : Forces 17 181 20 [1,3,0,12,14,16,9,0,15,8,10,17,19,6,5,2] [] Required := by
  refine collision 4 6 12 15 30 ?_
  decide +kernel

theorem step174906 : Forces 17 181 19 [1,3,0,12,14,16,9,0,15,8,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165112 : Forces 17 181 18 [1,3,0,12,14,16,9,0,15,8,10,17,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174906
  decide +kernel

theorem step165113 : Forces 17 181 18 [1,3,0,12,14,16,9,0,15,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step141967 : Forces 17 181 17 [1,3,0,12,14,16,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165112⟩, step165113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165114 : Forces 17 181 18 [1,3,0,12,14,0,9,16,15,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step165115 : Forces 17 181 18 [1,3,17,12,14,0,9,16,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step165116 : Forces 17 181 18 [1,3,0,12,14,17,9,16,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step165117 : Forces 17 181 18 [1,3,0,12,14,0,9,16,15,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step165118 : Forces 17 181 18 [1,3,0,12,14,0,9,16,15,8,10,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step141968 : Forces 17 181 17 [1,3,0,12,14,0,9,16,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165115⟩, True.intro⟩, True.intro⟩, step165116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165117⟩, step165118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141969 : Forces 17 181 17 [1,3,0,12,14,0,9,0,15,8,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step141970 : Forces 17 181 17 [1,3,0,12,14,0,9,0,15,8,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(128,p 0x85062c83143989325a0e549314418834618830c2),(385,p 0x84e62c6b1431892e520e44731439882c518828c2),(1666,p 0xc98c59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step112276 : Forces 17 181 16 [1,3,0,12,14,0,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141966⟩, True.intro⟩, True.intro⟩, step141967⟩, True.intro⟩, step141968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141969⟩, step141970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112277 : Forces 17 181 16 [1,3,0,12,14,0,9,0,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 10005 [(345,p 0x2141ac20d58f6a8cae5a0e4c8314398834618830c2),(345,p 0x2141ac20d58e6a8cae5a0e4c8314398834518828c2),(2413,p 0x990840631818c6)] ?_
  decide +kernel

theorem step112278 : Forces 17 181 16 [1,3,0,12,14,0,9,0,0,8,10,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89716 : Forces 17 181 15 [1,3,0,12,14,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112273⟩, True.intro⟩, True.intro⟩, step112274⟩, True.intro⟩, step112275⟩, step112276⟩, True.intro⟩, True.intro⟩, step112277⟩, step112278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112279 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112280 : Forces 17 181 16 [1,3,15,12,0,14,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step141971 : Forces 17 181 17 [1,3,0,12,15,14,9,0,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step141972 : Forces 17 181 17 [1,3,16,12,15,14,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c264210)] ?_
  decide +kernel

theorem step141973 : Forces 17 181 17 [1,3,0,12,15,14,9,16,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step141974 : Forces 17 181 17 [1,3,0,12,15,14,9,0,16,8,10,0,0,6,5,2] [] Required := by
  refine priced 10006 [(429,p 0x10c28316418a1ac4992d0716830941442083c718838c2),(428,p 0x216cc62c631454941c420c24418820c2),(143,p 0x10b26316318a26420e24418820c2),(143,p 0x18c60842018c6)] ?_
  decide +kernel

theorem step141975 : Forces 17 181 17 [1,3,0,12,15,14,9,0,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 10001 [(513,p 0x10a0d6106ac83546d92d0716830941442083c718838c2),(256,p 0x109ad6174c841c420c24418820c2),(769,p 0x4c842018c6)] ?_
  decide +kernel

theorem step141976 : Forces 17 181 17 [1,3,0,12,15,14,9,0,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112281 : Forces 17 181 16 [1,3,0,12,15,14,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141973⟩, step141974⟩, True.intro⟩, True.intro⟩, step141975⟩, step141976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141977 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step141978 : Forces 17 181 17 [1,3,16,12,0,14,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step165119 : Forces 17 181 18 [1,3,0,12,16,14,9,15,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165120 : Forces 17 181 18 [1,3,17,12,16,14,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step165121 : Forces 17 181 18 [1,3,0,12,16,14,9,15,17,8,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d62463103c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step165122 : Forces 17 181 18 [1,3,0,12,16,14,9,15,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938b4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step165123 : Forces 17 181 18 [1,3,0,12,16,14,9,15,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step141979 : Forces 17 181 17 [1,3,0,12,16,14,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165121⟩, True.intro⟩, True.intro⟩, step165122⟩, step165123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141980 : Forces 17 181 17 [1,3,0,12,0,14,9,15,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step165124 : Forces 17 181 18 [1,3,0,12,0,14,9,15,0,8,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165125 : Forces 17 181 18 [1,3,17,12,0,14,9,15,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x735a2929162948)] ?_
  decide +kernel

theorem step165126 : Forces 17 181 18 [1,3,0,12,17,14,9,15,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step165127 : Forces 17 181 18 [1,3,0,12,0,14,9,15,17,8,10,16,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0d6106ac835435a92641483c718838c2),(445,p 0x2135ac1e294824418820c2),(222,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step165128 : Forces 17 181 18 [1,3,0,12,0,14,9,15,0,8,10,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141981 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,8,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165125⟩, True.intro⟩, step165126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141982 : Forces 17 181 17 [1,3,0,12,0,14,9,15,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c731464b4a05a4e25262239482c518828c2),(714,p 0x366316318a2e525025271e294824418820c2),(477,p 0x18c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step112282 : Forces 17 181 16 [1,3,0,12,0,14,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141978⟩, True.intro⟩, step141979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141980⟩, True.intro⟩, True.intro⟩, step141981⟩, step141982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112283 : Forces 17 181 16 [1,3,0,12,0,14,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112284 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 9998 [(395,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(131,p 0x2141ac20d5906a8cb25a0e29062241483c618830c2),(132,p 0x426b585d321071a294824418820c2),(526,p 0x1ad69544841c294a1c318818c2)] ?_
  decide +kernel

theorem step112285 : Forces 17 181 16 [1,3,0,12,0,14,9,0,0,8,10,0,15,6,5,2] [] Required := by
  refine priced 10005 [(313,p 0x10a0c590628cae5a0e290622414834618830c2),(937,p 0xe98c58c628baa4a0e21061e314824418820c2),(104,p 0x3663165d321071e314824418820c2),(208,p 0x94a4294a)] ?_
  decide +kernel

theorem step89717 : Forces 17 181 15 [1,3,0,12,0,14,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112280⟩, True.intro⟩, step112281⟩, True.intro⟩, True.intro⟩, step112282⟩, step112283⟩, True.intro⟩, True.intro⟩, step112284⟩, step112285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112286 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step112287 : Forces 17 181 16 [1,3,15,12,0,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step141983 : Forces 17 181 17 [1,3,0,12,15,0,9,14,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step141984 : Forces 17 181 17 [1,3,16,12,15,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step165129 : Forces 17 181 18 [1,3,0,12,15,16,9,14,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165130 : Forces 17 181 18 [1,3,17,12,15,16,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step165131 : Forces 17 181 18 [1,3,0,12,15,16,9,14,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165132 : Forces 17 181 18 [1,3,0,12,15,16,9,14,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step165133 : Forces 17 181 18 [1,3,0,12,15,16,9,14,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step141985 : Forces 17 181 17 [1,3,0,12,15,16,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165131⟩, True.intro⟩, True.intro⟩, step165132⟩, step165133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141986 : Forces 17 181 17 [1,3,0,12,15,0,9,14,16,8,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step165134 : Forces 17 181 18 [1,3,0,12,15,0,9,14,0,8,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165135 : Forces 17 181 18 [1,3,17,12,15,0,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step165136 : Forces 17 181 18 [1,3,0,12,15,17,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step165137 : Forces 17 181 18 [1,3,0,12,15,0,9,14,17,8,10,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step165138 : Forces 17 181 18 [1,3,0,12,15,0,9,14,0,8,10,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step141987 : Forces 17 181 17 [1,3,0,12,15,0,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165135⟩, True.intro⟩, True.intro⟩, step165136⟩, True.intro⟩, True.intro⟩, step165137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141988 : Forces 17 181 17 [1,3,0,12,15,0,9,14,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112288 : Forces 17 181 16 [1,3,0,12,15,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141984⟩, True.intro⟩, True.intro⟩, step141985⟩, True.intro⟩, True.intro⟩, step141986⟩, True.intro⟩, True.intro⟩, step141987⟩, step141988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141989 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step141990 : Forces 17 181 17 [1,3,16,12,0,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step165139 : Forces 17 181 18 [1,3,0,12,16,15,9,14,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165140 : Forces 17 181 18 [1,3,17,12,16,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step165141 : Forces 17 181 18 [1,3,0,12,16,15,9,14,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step177371 : Forces 17 181 20 [1,3,0,12,16,15,9,14,0,8,10,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177372 : Forces 17 181 20 [1,3,19,12,16,15,9,14,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step177373 : Forces 17 181 20 [1,3,0,12,16,15,9,14,19,8,10,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step177374 : Forces 17 181 20 [1,3,0,12,16,15,9,14,0,8,10,17,19,6,5,2] [] Required := by
  refine collision 3 7 10 14 52 ?_
  decide +kernel

theorem step174907 : Forces 17 181 19 [1,3,0,12,16,15,9,14,0,8,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165142 : Forces 17 181 18 [1,3,0,12,16,15,9,14,0,8,10,17,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174907
  decide +kernel

theorem step165143 : Forces 17 181 18 [1,3,0,12,16,15,9,14,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step141991 : Forces 17 181 17 [1,3,0,12,16,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165141⟩, True.intro⟩, True.intro⟩, step165142⟩, step165143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141992 : Forces 17 181 17 [1,3,0,12,0,15,9,14,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step165144 : Forces 17 181 18 [1,3,0,12,0,15,9,14,0,8,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165145 : Forces 17 181 18 [1,3,17,12,0,15,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x735a2929162948)] ?_
  decide +kernel

theorem step165146 : Forces 17 181 18 [1,3,0,12,17,15,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step165147 : Forces 17 181 18 [1,3,0,12,0,15,9,14,17,8,10,16,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x8506b0835639aa2239482c518828c2),(641,p 0x2135ac1e294824418820c2),(1154,p 0x294a)] ?_
  decide +kernel

theorem step165148 : Forces 17 181 18 [1,3,0,12,0,15,9,14,0,8,10,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step141993 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165145⟩, True.intro⟩, step165146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141994 : Forces 17 181 17 [1,3,0,12,0,15,9,14,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c731464b4a05a4e25262239482c518828c2),(714,p 0x366316318a2e525025271e294824418820c2),(477,p 0x18c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step112289 : Forces 17 181 16 [1,3,0,12,0,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141990⟩, True.intro⟩, step141991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141992⟩, True.intro⟩, True.intro⟩, step141993⟩, step141994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112290 : Forces 17 181 16 [1,3,0,12,0,0,9,14,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112291 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x2141ac20d58e6a8c96940b49c9a2394834518828c2),(344,p 0x6b5a25291e294a1c318818c2),(2069,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step112292 : Forces 17 181 16 [1,3,0,12,0,0,9,14,0,8,10,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(625,p 0xd98c58c628b94940949c89e294824418820c2),(833,p 0xc98c58a4a479629481c318818c2),(1458,p 0x1a294a)] ?_
  decide +kernel

theorem step89718 : Forces 17 181 15 [1,3,0,12,0,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112287⟩, True.intro⟩, step112288⟩, step112289⟩, True.intro⟩, True.intro⟩, step112290⟩, True.intro⟩, True.intro⟩, step112291⟩, step112292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112293 : Forces 17 181 16 [1,3,0,12,0,0,9,0,14,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step112294 : Forces 17 181 16 [1,3,15,12,0,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step141995 : Forces 17 181 17 [1,3,0,12,15,0,9,0,14,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step141996 : Forces 17 181 17 [1,3,16,12,15,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step165149 : Forces 17 181 18 [1,3,0,12,15,16,9,0,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step165150 : Forces 17 181 18 [1,3,17,12,15,16,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step165151 : Forces 17 181 18 [1,3,0,12,15,16,9,17,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step165152 : Forces 17 181 18 [1,3,0,12,15,16,9,0,14,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step165153 : Forces 17 181 18 [1,3,0,12,15,16,9,0,14,8,10,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step141997 : Forces 17 181 17 [1,3,0,12,15,16,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165152⟩, step165153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141998 : Forces 17 181 17 [1,3,0,12,15,0,9,16,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step141999 : Forces 17 181 17 [1,3,0,12,15,0,9,0,14,8,10,16,0,6,5,2] [] Required := by
  refine priced 10006 [(313,p 0x8506b07b5635aa2e5a0e4c831439882c518828c2),(625,p 0x42835839ab2e520e44731439882c518828c2),(1562,p 0x10840631818c6)] ?_
  decide +kernel

theorem step142000 : Forces 17 181 17 [1,3,0,12,15,0,9,0,14,8,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112295 : Forces 17 181 16 [1,3,0,12,15,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141996⟩, True.intro⟩, True.intro⟩, step141997⟩, True.intro⟩, step141998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141999⟩, step142000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142001 : Forces 17 181 17 [1,3,0,12,0,15,9,0,14,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step142002 : Forces 17 181 17 [1,3,16,12,0,15,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step165154 : Forces 17 181 18 [1,3,0,12,16,15,9,0,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step165155 : Forces 17 181 18 [1,3,17,12,16,15,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step165156 : Forces 17 181 18 [1,3,0,12,16,15,9,17,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step177375 : Forces 17 181 20 [1,3,0,12,16,15,9,0,14,8,10,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177376 : Forces 17 181 20 [1,3,19,12,16,15,9,0,14,8,10,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step177377 : Forces 17 181 20 [1,3,0,12,16,15,9,19,14,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 28 ?_
  decide +kernel

theorem step177378 : Forces 17 181 20 [1,3,0,12,16,15,9,0,14,8,10,17,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step174908 : Forces 17 181 19 [1,3,0,12,16,15,9,0,14,8,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165157 : Forces 17 181 18 [1,3,0,12,16,15,9,0,14,8,10,17,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174908
  decide +kernel

theorem step165158 : Forces 17 181 18 [1,3,0,12,16,15,9,0,14,8,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step142003 : Forces 17 181 17 [1,3,0,12,16,15,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165157⟩, step165158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142004 : Forces 17 181 17 [1,3,0,12,0,15,9,16,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x10ba6316318a1e314824418820c2),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step142005 : Forces 17 181 17 [1,3,0,12,0,15,9,0,14,8,10,16,0,6,5,2] [] Required := by
  refine priced 10005 [(420,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(209,p 0x2135ac2a4a0e21061e294824418820c2),(280,p 0x109ad61321071a294824418820c2),(769,p 0x10840529418c6)] ?_
  decide +kernel

theorem step142006 : Forces 17 181 17 [1,3,0,12,0,15,9,0,14,8,10,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step112296 : Forces 17 181 16 [1,3,0,12,0,15,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142002⟩, True.intro⟩, step142003⟩, True.intro⟩, True.intro⟩, step142004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142005⟩, step142006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112297 : Forces 17 181 16 [1,3,0,12,0,0,9,15,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(222,p 0x8613d8b1ac50c6249a239482c518828c2),(445,p 0x861358b18c50c6249a239482c518828c2),(333,p 0x42d98c58c62889e314824418820c2),(333,p 0x42d98c58c62889a294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step112298 : Forces 17 181 16 [1,3,0,12,0,0,9,0,14,8,10,15,0,6,5,2] [] Required := by
  refine priced 10001 [(652,p 0x10a0d6106ac73545cb41c9a2394834518828c2),(218,p 0x835a4c841c79a294824418820c2),(2173,p 0x421034529418c6)] ?_
  decide +kernel

theorem step112299 : Forces 17 181 16 [1,3,0,12,0,0,9,0,14,8,10,0,15,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x109cc58d62863125ca41c89e39482c518828c2),(666,p 0x6cc62c631454941c89e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step89719 : Forces 17 181 15 [1,3,0,12,0,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112294⟩, True.intro⟩, step112295⟩, step112296⟩, True.intro⟩, step112297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112298⟩, step112299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89720 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,8,10,14,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d51964b41caa2394834618830c2),(1,p 0x1ad69321081a294a1c318818c2),(6,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step89721 : Forces 17 181 15 [1,3,0,12,0,0,9,0,0,8,10,0,14,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x21418b1cc5195cb41c9a239482c518828c2),(476,p 0x1d318b18c51754941c89e314824418820c2),(953,p 0x18c61544841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71593 : Forces 17 181 14 [1,3,0,12,0,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89715⟩, True.intro⟩, step89716⟩, step89717⟩, True.intro⟩, step89718⟩, step89719⟩, True.intro⟩, True.intro⟩, step89720⟩, step89721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53326 : Forces 17 181 13 [1,3,0,12,0,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71593
  decide +kernel

end Pure17L181
