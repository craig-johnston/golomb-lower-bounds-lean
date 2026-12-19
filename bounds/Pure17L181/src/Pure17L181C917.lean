import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87410 : Forces 17 181 15 [1,3,0,0,8,0,12,0,0,9,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step87411 : Forces 17 181 15 [1,3,14,0,8,0,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step107498 : Forces 17 181 16 [1,3,0,14,8,0,12,0,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step107499 : Forces 17 181 16 [1,3,15,14,8,0,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step107500 : Forces 17 181 16 [1,3,0,14,8,15,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x2185062c83146592d0714830941442083c718838c2),(555,p 0x74c630aa2420e1c318818c2),(556,p 0x264210)] ?_
  decide +kernel

theorem step107501 : Forces 17 181 16 [1,3,0,14,8,0,12,15,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(167,p 0x2185062c831464c4a05a4e54931441883c718838c2),(666,p 0x2184d62c631464b4a0524e44831439882c518828c2),(111,p 0x2184d62c63145cb4a0524e44831439882c518828c2),(56,p 0x2174c62c63145ca4a04a4e44731431882c518828c2),(444,p 0x94a4318c)] ?_
  decide +kernel

theorem step135407 : Forces 17 181 17 [1,3,0,14,8,0,12,0,15,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step135408 : Forces 17 181 17 [1,3,16,14,8,0,12,0,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135409 : Forces 17 181 17 [1,3,0,14,8,16,12,0,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step135410 : Forces 17 181 17 [1,3,0,14,8,0,12,16,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c628631244831439882c518828c2)] ?_
  decide +kernel

theorem step135411 : Forces 17 181 17 [1,3,0,14,8,0,12,0,15,9,10,16,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab2e520e44831439882c518828c2)] ?_
  decide +kernel

theorem step135412 : Forces 17 181 17 [1,3,0,14,8,0,12,0,15,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 14 22 ?_
  decide +kernel

theorem step107502 : Forces 17 181 16 [1,3,0,14,8,0,12,0,15,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135408⟩, True.intro⟩, True.intro⟩, step135409⟩, True.intro⟩, step135410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135411⟩, step135412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107503 : Forces 17 181 16 [1,3,0,14,8,0,12,0,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(778,p 0x10a0d60e6accae520e44831439882c518828c2),(444,p 0x6b5a55121071e318a1c318818c2),(445,p 0x4c8420318c)] ?_
  decide +kernel

theorem step107504 : Forces 17 181 16 [1,3,0,14,8,0,12,0,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x109cc58d628cae520e4c8314398834518828c2),(1,p 0x32631655121071e318a1c318818c2)] ?_
  decide +kernel

theorem step87412 : Forces 17 181 15 [1,3,0,14,8,0,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107499⟩, True.intro⟩, True.intro⟩, step107500⟩, True.intro⟩, step107501⟩, step107502⟩, True.intro⟩, True.intro⟩, step107503⟩, step107504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87413 : Forces 17 181 15 [1,3,0,0,8,14,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 9994 [(194,p 0x430a0c590628eb25a0e2d061482913c718838c2),(97,p 0x430a0c590628db25a0e2d061482913c718838c2),(97,p 0x430a0c58f628cb25a0e2d061482913c718838c2),(97,p 0x430a0c58f628cb25a0e29061282913c618830c2),(486,p 0x759318b2a890838b1c318818c2),(485,p 0x1d318c2a890838b1c318818c2)] ?_
  decide +kernel

theorem step107505 : Forces 17 181 16 [1,3,0,0,8,0,12,14,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step107506 : Forces 17 181 16 [1,3,15,0,8,0,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step135413 : Forces 17 181 17 [1,3,0,15,8,0,12,14,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step135414 : Forces 17 181 17 [1,3,16,15,8,0,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159889 : Forces 17 181 18 [1,3,0,15,8,16,12,14,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step159890 : Forces 17 181 18 [1,3,17,15,8,16,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step159891 : Forces 17 181 18 [1,3,0,15,8,16,12,14,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step159892 : Forces 17 181 18 [1,3,0,15,8,16,12,14,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step159893 : Forces 17 181 18 [1,3,0,15,8,16,12,14,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step135415 : Forces 17 181 17 [1,3,0,15,8,16,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159891⟩, True.intro⟩, True.intro⟩, step159892⟩, step159893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159894 : Forces 17 181 18 [1,3,0,15,8,0,12,14,16,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step159895 : Forces 17 181 18 [1,3,17,15,8,0,12,14,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step159896 : Forces 17 181 18 [1,3,0,15,8,17,12,14,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step159897 : Forces 17 181 18 [1,3,0,15,8,0,12,14,16,9,10,17,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831439882c518828c2)] ?_
  decide +kernel

theorem step159898 : Forces 17 181 18 [1,3,0,15,8,0,12,14,16,9,10,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step135416 : Forces 17 181 17 [1,3,0,15,8,0,12,14,16,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159895⟩, True.intro⟩, True.intro⟩, step159896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159897⟩, step159898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135417 : Forces 17 181 17 [1,3,0,15,8,0,12,14,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step135418 : Forces 17 181 17 [1,3,0,15,8,0,12,14,0,9,10,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84e62c6b1464b4a0524e4c8314398834518828c2),(1,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step107507 : Forces 17 181 16 [1,3,0,15,8,0,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135414⟩, True.intro⟩, True.intro⟩, step135415⟩, True.intro⟩, True.intro⟩, step135416⟩, True.intro⟩, True.intro⟩, step135417⟩, step135418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135419 : Forces 17 181 17 [1,3,0,0,8,15,12,14,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step135420 : Forces 17 181 17 [1,3,16,0,8,15,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159899 : Forces 17 181 18 [1,3,0,16,8,15,12,14,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step159900 : Forces 17 181 18 [1,3,17,16,8,15,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 41 ?_
  decide +kernel

theorem step159901 : Forces 17 181 18 [1,3,0,16,8,15,12,14,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159902 : Forces 17 181 18 [1,3,0,16,8,15,12,14,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step159903 : Forces 17 181 18 [1,3,0,16,8,15,12,14,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step135421 : Forces 17 181 17 [1,3,0,16,8,15,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159901⟩, True.intro⟩, True.intro⟩, step159902⟩, step159903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135422 : Forces 17 181 17 [1,3,0,0,8,15,12,14,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step135423 : Forces 17 181 17 [1,3,0,0,8,15,12,14,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step135424 : Forces 17 181 17 [1,3,0,0,8,15,12,14,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step107508 : Forces 17 181 16 [1,3,0,0,8,15,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135420⟩, step135421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135422⟩, True.intro⟩, True.intro⟩, step135423⟩, step135424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135425 : Forces 17 181 17 [1,3,0,0,8,0,12,14,15,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135426 : Forces 17 181 17 [1,3,16,0,8,0,12,14,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135427 : Forces 17 181 17 [1,3,0,16,8,0,12,14,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step135428 : Forces 17 181 17 [1,3,0,0,8,16,12,14,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step135429 : Forces 17 181 17 [1,3,0,0,8,0,12,14,15,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step135430 : Forces 17 181 17 [1,3,0,0,8,0,12,14,15,9,10,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step107509 : Forces 17 181 16 [1,3,0,0,8,0,12,14,15,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135426⟩, step135427⟩, True.intro⟩, step135428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135429⟩, step135430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107510 : Forces 17 181 16 [1,3,0,0,8,0,12,14,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(208,p 0x2141ac1cd58d6a8c96940a49c890628f2c518828c2),(1042,p 0x1ad68a4a468c628b1c318818c2)] ?_
  decide +kernel

theorem step107511 : Forces 17 181 16 [1,3,0,0,8,0,12,14,0,9,10,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87414 : Forces 17 181 15 [1,3,0,0,8,0,12,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107506⟩, step107507⟩, True.intro⟩, step107508⟩, True.intro⟩, True.intro⟩, step107509⟩, True.intro⟩, True.intro⟩, step107510⟩, step107511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107512 : Forces 17 181 16 [1,3,0,0,8,0,12,0,14,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step107513 : Forces 17 181 16 [1,3,15,0,8,0,12,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step107514 : Forces 17 181 16 [1,3,0,15,8,0,12,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step107515 : Forces 17 181 16 [1,3,0,0,8,15,12,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step135431 : Forces 17 181 17 [1,3,0,0,8,0,12,15,14,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135432 : Forces 17 181 17 [1,3,16,0,8,0,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159904 : Forces 17 181 18 [1,3,0,16,8,0,12,15,14,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step159905 : Forces 17 181 18 [1,3,17,16,8,0,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step159906 : Forces 17 181 18 [1,3,0,16,8,17,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step159907 : Forces 17 181 18 [1,3,0,16,8,0,12,15,14,9,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step159908 : Forces 17 181 18 [1,3,0,16,8,0,12,15,14,9,10,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step135433 : Forces 17 181 17 [1,3,0,16,8,0,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159905⟩, True.intro⟩, True.intro⟩, step159906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159907⟩, step159908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159909 : Forces 17 181 18 [1,3,0,0,8,16,12,15,14,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c40f34618830c2),(4,p 0x10c28316358a18c48f34618830c2),(12,p 0x10c27316358a18c48f34518828c2),(8,p 0x85b318b18c50b24418820c2),(4,p 0x36c98c5891c318818c2),(2,p 0xd98c6091c318818c2)] ?_
  decide +kernel

theorem step159910 : Forces 17 181 18 [1,3,17,0,8,16,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6302108)] ?_
  decide +kernel

theorem step159911 : Forces 17 181 18 [1,3,0,17,8,16,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step159912 : Forces 17 181 18 [1,3,0,0,8,16,12,15,14,9,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step159913 : Forces 17 181 18 [1,3,0,0,8,16,12,15,14,9,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step135434 : Forces 17 181 17 [1,3,0,0,8,16,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159910⟩, step159911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159912⟩, step159913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159914 : Forces 17 181 18 [1,3,0,0,8,0,12,15,14,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step159915 : Forces 17 181 18 [1,3,17,0,8,0,12,15,14,9,10,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step159916 : Forces 17 181 18 [1,3,0,17,8,0,12,15,14,9,10,16,0,6,5,2] [] Required := by
  refine priced 10000 [(222,p 0x10a0d6106ac7b54549314418834618830c2),(667,p 0x8506b0735644831439882c518828c2),(1333,p 0x631818c6)] ?_
  decide +kernel

theorem step159917 : Forces 17 181 18 [1,3,0,0,8,17,12,15,14,9,10,16,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step159918 : Forces 17 181 18 [1,3,0,0,8,0,12,15,14,9,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step135435 : Forces 17 181 17 [1,3,0,0,8,0,12,15,14,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step159914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159915⟩, step159916⟩, True.intro⟩, step159917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135436 : Forces 17 181 17 [1,3,0,0,8,0,12,15,14,9,10,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step107516 : Forces 17 181 16 [1,3,0,0,8,0,12,15,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135432⟩, step135433⟩, True.intro⟩, step135434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135435⟩, step135436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135437 : Forces 17 181 17 [1,3,0,0,8,0,12,0,14,9,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step135438 : Forces 17 181 17 [1,3,16,0,8,0,12,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135439 : Forces 17 181 17 [1,3,0,16,8,0,12,0,14,9,10,15,0,6,5,2] [] Required := by
  refine priced 9997 [(263,p 0x10a0d6106ac835435a9325a0e54931441883c618830c2),(526,p 0x42835839ab2e520e44831439882c518828c2),(264,p 0x6b5a21081a318a1c318818c2),(1052,p 0x10840631818c6)] ?_
  decide +kernel

theorem step135440 : Forces 17 181 17 [1,3,0,0,8,16,12,0,14,9,10,15,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x10a0d6106ac835435a932620e2d061482913c718838c2),(238,p 0x10a0d6106ac835435a9325a0e29061482913c718838c2),(953,p 0xe6b4890838b1c318818c2)] ?_
  decide +kernel

theorem step159919 : Forces 17 181 18 [1,3,0,0,8,0,12,16,14,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step159920 : Forces 17 181 18 [1,3,17,0,8,0,12,16,14,9,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step159921 : Forces 17 181 18 [1,3,0,17,8,0,12,16,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step159922 : Forces 17 181 18 [1,3,0,0,8,17,12,16,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step159923 : Forces 17 181 18 [1,3,0,0,8,0,12,16,14,9,10,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step135441 : Forces 17 181 17 [1,3,0,0,8,0,12,16,14,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step159919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159920⟩, step159921⟩, True.intro⟩, step159922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135442 : Forces 17 181 17 [1,3,0,0,8,0,12,0,14,9,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step107517 : Forces 17 181 16 [1,3,0,0,8,0,12,0,14,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135438⟩, step135439⟩, True.intro⟩, step135440⟩, True.intro⟩, step135441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107518 : Forces 17 181 16 [1,3,0,0,8,0,12,0,14,9,10,0,15,6,5,2] [] Required := by
  refine priced 9999 [(136,p 0x10a0c58d62863125cb41c992628f34518828c2),(680,p 0x109cc58d62863125ca41c990628f34518828c2),(136,p 0x3263164c841c78c628b1c318818c2),(272,p 0x63184c841c78c628b1c318818c2),(137,p 0x631844841c78c62891c318818c2),(68,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step87415 : Forces 17 181 15 [1,3,0,0,8,0,12,0,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107513⟩, step107514⟩, True.intro⟩, step107515⟩, True.intro⟩, step107516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107517⟩, step107518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87416 : Forces 17 181 15 [1,3,0,0,8,0,12,0,0,9,10,14,0,6,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42835841ab20d51b64b41ca92629134618830c2),(164,p 0x42835841ab20d51964b41ca92628f34618830c2),(328,p 0x42835841ab1cd51964b41c990628f34618830c2),(410,p 0x1321080c63091c318818c2),(901,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step87417 : Forces 17 181 15 [1,3,0,0,8,0,12,0,0,9,10,0,14,6,5,2] [] Required := by
  refine priced 3 [(1,p 0xd98c5954c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71305 : Forces 17 181 14 [1,3,0,0,8,0,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87411⟩, step87412⟩, True.intro⟩, step87413⟩, True.intro⟩, step87414⟩, step87415⟩, True.intro⟩, True.intro⟩, step87416⟩, step87417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52329 : Forces 17 181 13 [1,3,0,0,8,0,12,0,0,9,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71305
  decide +kernel

theorem step87418 : Forces 17 181 15 [1,3,0,0,8,0,0,12,0,9,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step87419 : Forces 17 181 15 [1,3,14,0,8,0,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a523c63182108)] ?_
  decide +kernel

theorem step87420 : Forces 17 181 15 [1,3,0,14,8,0,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0c590628c989417549314418834618830c2),(1,p 0x430a0c58e628c989417549314418834618830c2),(2,p 0x42e98c58c628b96941344731431882c518828c2)] ?_
  decide +kernel

theorem step107519 : Forces 17 181 16 [1,3,0,0,8,14,0,12,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step107520 : Forces 17 181 16 [1,3,15,0,8,14,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step107521 : Forces 17 181 16 [1,3,0,15,8,14,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(431,p 0x2185062c731464c4a0b94730939441c834618830c2),(115,p 0x2185062c731464b4a0b92730839441c834618830c2),(374,p 0x10ba6316318a2e5a504c839839ca2c518828c2),(28,p 0x42c98c59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step135443 : Forces 17 181 17 [1,3,0,0,8,14,15,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step135444 : Forces 17 181 17 [1,3,16,0,8,14,15,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159924 : Forces 17 181 18 [1,3,0,16,8,14,15,12,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step159925 : Forces 17 181 18 [1,3,17,16,8,14,15,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 41 ?_
  decide +kernel

theorem step159926 : Forces 17 181 18 [1,3,0,16,8,14,15,12,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 38 ?_
  decide +kernel

theorem step159927 : Forces 17 181 18 [1,3,0,16,8,14,15,12,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step159928 : Forces 17 181 18 [1,3,0,16,8,14,15,12,0,9,10,0,17,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c58d628c96940b49c524c34618830c2),(666,p 0x64c62c52521c318818c2)] ?_
  decide +kernel

theorem step135445 : Forces 17 181 17 [1,3,0,16,8,14,15,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159926⟩, True.intro⟩, True.intro⟩, step159927⟩, step159928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135446 : Forces 17 181 17 [1,3,0,0,8,14,15,12,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step135447 : Forces 17 181 17 [1,3,0,0,8,14,15,12,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2)] ?_
  decide +kernel

theorem step135448 : Forces 17 181 17 [1,3,0,0,8,14,15,12,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step107522 : Forces 17 181 16 [1,3,0,0,8,14,15,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135444⟩, step135445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135446⟩, True.intro⟩, True.intro⟩, step135447⟩, step135448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107523 : Forces 17 181 16 [1,3,0,0,8,14,0,12,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2185062c7314318918c41728e612729134618830c2),(2,p 0x1d318c10738b1c318818c2),(1,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step107524 : Forces 17 181 16 [1,3,0,0,8,14,0,12,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98941728e612729134618830c2),(334,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step107525 : Forces 17 181 16 [1,3,0,0,8,14,0,12,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 10002 [(227,p 0x10a0c58e628c96941728e612729134618830c2),(455,p 0x10a0c58d628c96941724e610728f34618830c2),(303,p 0x3263165494a088e730b1c318818c2),(303,p 0x18c60a4a488e73091c318818c2)] ?_
  decide +kernel

theorem step87421 : Forces 17 181 15 [1,3,0,0,8,14,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107520⟩, step107521⟩, True.intro⟩, True.intro⟩, step107522⟩, True.intro⟩, step107523⟩, True.intro⟩, True.intro⟩, step107524⟩, step107525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107526 : Forces 17 181 16 [1,3,0,0,8,0,14,12,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step107527 : Forces 17 181 16 [1,3,15,0,8,0,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step135449 : Forces 17 181 17 [1,3,0,15,8,0,14,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step135450 : Forces 17 181 17 [1,3,16,15,8,0,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159929 : Forces 17 181 18 [1,3,0,15,8,16,14,12,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step159930 : Forces 17 181 18 [1,3,17,15,8,16,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a),(4,p 0x430a0c58d628c96940b49c524c),(12,p 0x4309cc58d628c96940a49c4a4c),(8,p 0x216cc62c63145ca4a04a4e),(4,p 0x1b64c62c5252),(2,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step159931 : Forces 17 181 18 [1,3,0,15,8,16,14,12,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159932 : Forces 17 181 18 [1,3,0,15,8,16,14,12,0,9,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8c98940b49c4a4c34618830c2),(1429,p 0x94a418c6)] ?_
  decide +kernel

theorem step159933 : Forces 17 181 18 [1,3,0,15,8,16,14,12,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step135451 : Forces 17 181 17 [1,3,0,15,8,16,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159931⟩, True.intro⟩, True.intro⟩, step159932⟩, step159933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159934 : Forces 17 181 18 [1,3,0,15,8,0,14,12,16,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step159935 : Forces 17 181 18 [1,3,17,15,8,0,14,12,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step159936 : Forces 17 181 18 [1,3,0,15,8,17,14,12,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step159937 : Forces 17 181 18 [1,3,0,15,8,0,14,12,16,9,10,17,0,6,5,2] [] Required := by
  refine priced 10000 [(222,p 0x10a0d6106ac7b54549314418834618830c2),(667,p 0x8506b0735644831439882c518828c2),(1333,p 0x631818c6)] ?_
  decide +kernel

theorem step159938 : Forces 17 181 18 [1,3,0,15,8,0,14,12,16,9,10,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step135452 : Forces 17 181 17 [1,3,0,15,8,0,14,12,16,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159935⟩, True.intro⟩, True.intro⟩, step159936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159937⟩, step159938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135453 : Forces 17 181 17 [1,3,0,15,8,0,14,12,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step135454 : Forces 17 181 17 [1,3,0,15,8,0,14,12,0,9,10,0,16,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x84f62c6b1464b4a0524e44831439882c518828c2),(833,p 0xc98c59525281a318a1c318818c2)] ?_
  decide +kernel

theorem step107528 : Forces 17 181 16 [1,3,0,15,8,0,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135450⟩, True.intro⟩, True.intro⟩, step135451⟩, True.intro⟩, True.intro⟩, step135452⟩, True.intro⟩, True.intro⟩, step135453⟩, step135454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135455 : Forces 17 181 17 [1,3,0,0,8,15,14,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step135456 : Forces 17 181 17 [1,3,16,0,8,15,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159939 : Forces 17 181 18 [1,3,0,16,8,15,14,12,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step159940 : Forces 17 181 18 [1,3,17,16,8,15,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 41 ?_
  decide +kernel

theorem step159941 : Forces 17 181 18 [1,3,0,16,8,15,14,12,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159942 : Forces 17 181 18 [1,3,0,16,8,15,14,12,0,9,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8c98940b49c4a4c34618830c2),(1429,p 0x94a418c6)] ?_
  decide +kernel

theorem step159943 : Forces 17 181 18 [1,3,0,16,8,15,14,12,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step135457 : Forces 17 181 17 [1,3,0,16,8,15,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159941⟩, True.intro⟩, True.intro⟩, step159942⟩, step159943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135458 : Forces 17 181 17 [1,3,0,0,8,15,14,12,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step135459 : Forces 17 181 17 [1,3,0,0,8,15,14,12,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step135460 : Forces 17 181 17 [1,3,0,0,8,15,14,12,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step107529 : Forces 17 181 16 [1,3,0,0,8,15,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135456⟩, step135457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135458⟩, True.intro⟩, True.intro⟩, step135459⟩, step135460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135461 : Forces 17 181 17 [1,3,0,0,8,0,14,12,15,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135462 : Forces 17 181 17 [1,3,16,0,8,0,14,12,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135463 : Forces 17 181 17 [1,3,0,16,8,0,14,12,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step135464 : Forces 17 181 17 [1,3,0,0,8,16,14,12,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step135465 : Forces 17 181 17 [1,3,0,0,8,0,14,12,15,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step135466 : Forces 17 181 17 [1,3,0,0,8,0,14,12,15,9,10,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step107530 : Forces 17 181 16 [1,3,0,0,8,0,14,12,15,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135462⟩, step135463⟩, True.intro⟩, step135464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135465⟩, step135466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107531 : Forces 17 181 16 [1,3,0,0,8,0,14,12,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(208,p 0x2141ac1cd58d6a8c96940a49c890628f2c518828c2),(1042,p 0x1ad68a4a468c628b1c318818c2)] ?_
  decide +kernel

theorem step107532 : Forces 17 181 16 [1,3,0,0,8,0,14,12,0,9,10,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87422 : Forces 17 181 15 [1,3,0,0,8,0,14,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107527⟩, step107528⟩, True.intro⟩, step107529⟩, True.intro⟩, True.intro⟩, step107530⟩, True.intro⟩, True.intro⟩, step107531⟩, step107532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87423 : Forces 17 181 15 [1,3,0,0,8,0,0,12,14,9,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x430a0c58e628631231882ea92629134618830c2),(151,p 0x2184e62c631431892a890628d2c518828c2),(606,p 0x759318b2268c628b1c318818c2),(455,p 0x1d318c2268c628b1c318818c2)] ?_
  decide +kernel

theorem step87424 : Forces 17 181 15 [1,3,0,0,8,0,0,12,0,9,10,14,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab1ed51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1cd5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step87425 : Forces 17 181 15 [1,3,0,0,8,0,0,12,0,9,10,0,14,6,5,2] [] Required := by
  refine priced 10001 [(417,p 0x21418b1cc5192d282ea92629134618830c2),(312,p 0x21358b18c5172d282a890628d2c518828c2),(104,p 0xc98c59525282278c628b1c318818c2),(521,p 0x18c61525282268c628b1c318818c2),(104,p 0x631829292268c62891c318818c2)] ?_
  decide +kernel

theorem step71306 : Forces 17 181 14 [1,3,0,0,8,0,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87419⟩, step87420⟩, True.intro⟩, step87421⟩, step87422⟩, True.intro⟩, step87423⟩, True.intro⟩, True.intro⟩, step87424⟩, step87425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52330 : Forces 17 181 13 [1,3,0,0,8,0,0,12,0,9,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71306
  decide +kernel

theorem step87426 : Forces 17 181 15 [1,3,0,0,8,0,0,0,12,9,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624caea92628f34618830c2),(4,p 0x861418b1ac50c624baea90628f34618830c2),(12,p 0x861398b1ac50c624baa990628f34518828c2),(8,p 0x42d98c58c628aa688e628b24418820c2),(4,p 0x1b64c62c8a278c62891c318818c2),(2,p 0x1b318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step87427 : Forces 17 181 15 [1,3,14,0,8,0,0,0,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6913c63182108)] ?_
  decide +kernel

theorem step87428 : Forces 17 181 15 [1,3,0,14,8,0,0,0,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(95,p 0x430a0c5906286b12657549314418834618830c2),(762,p 0x4309cc58c62863125d544831439882c518828c2),(95,p 0x1d318c2279a318a1c318818c2),(572,p 0x1b318c2279a318a1c318818c2),(1047,p 0x89e318c),(96,p 0x1e318c)] ?_
  decide +kernel

theorem step87429 : Forces 17 181 15 [1,3,0,0,8,14,0,0,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x430a0c58e628631265728e612728f34618830c2),(2,p 0x74c63098e738b1c318818c2),(1,p 0x6cc63088e738b1c318818c2),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step107533 : Forces 17 181 16 [1,3,0,0,8,0,14,0,12,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step107534 : Forces 17 181 16 [1,3,15,0,8,0,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step135467 : Forces 17 181 17 [1,3,0,15,8,0,14,0,12,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step135468 : Forces 17 181 17 [1,3,16,15,8,0,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159944 : Forces 17 181 18 [1,3,0,15,8,16,14,0,12,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step159945 : Forces 17 181 18 [1,3,17,15,8,16,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step159946 : Forces 17 181 18 [1,3,0,15,8,16,14,17,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step159947 : Forces 17 181 18 [1,3,0,15,8,16,14,0,12,9,10,17,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1ad4992d07148309414420834618830c2),(1282,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step159948 : Forces 17 181 18 [1,3,0,15,8,16,14,0,12,9,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step135469 : Forces 17 181 17 [1,3,0,15,8,16,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159947⟩, step159948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159949 : Forces 17 181 18 [1,3,0,15,8,0,14,16,12,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step159950 : Forces 17 181 18 [1,3,17,15,8,0,14,16,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step159951 : Forces 17 181 18 [1,3,0,15,8,17,14,16,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 11 31 ?_
  decide +kernel

theorem step159952 : Forces 17 181 18 [1,3,0,15,8,0,14,16,12,9,10,17,0,6,5,2] [] Required := by
  refine priced 10000 [(222,p 0x10a0d6106ac7b54549314418834618830c2),(667,p 0x8506b0735644831439882c518828c2),(1333,p 0x631818c6)] ?_
  decide +kernel

theorem step159953 : Forces 17 181 18 [1,3,0,15,8,0,14,16,12,9,10,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step135470 : Forces 17 181 17 [1,3,0,15,8,0,14,16,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159950⟩, True.intro⟩, True.intro⟩, step159951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159952⟩, step159953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135471 : Forces 17 181 17 [1,3,0,15,8,0,14,0,12,9,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(263,p 0x10a0d6106ac835435a9325a0e54931441883c618830c2),(526,p 0x42835839ab2e520e44831439882c518828c2),(264,p 0x6b5a21081a318a1c318818c2),(1052,p 0x10840631818c6)] ?_
  decide +kernel

theorem step135472 : Forces 17 181 17 [1,3,0,15,8,0,14,0,12,9,10,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84e62c6b1431892e520e4c8314398834518828c2),(1,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step107535 : Forces 17 181 16 [1,3,0,15,8,0,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135468⟩, True.intro⟩, True.intro⟩, step135469⟩, True.intro⟩, step135470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135471⟩, step135472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135473 : Forces 17 181 17 [1,3,0,0,8,15,14,0,12,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step135474 : Forces 17 181 17 [1,3,16,0,8,15,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159954 : Forces 17 181 18 [1,3,0,16,8,15,14,0,12,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step159955 : Forces 17 181 18 [1,3,17,16,8,15,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step159956 : Forces 17 181 18 [1,3,0,16,8,15,14,17,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step159957 : Forces 17 181 18 [1,3,0,16,8,15,14,0,12,9,10,17,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1ad4992d07148309414420834618830c2),(1282,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step159958 : Forces 17 181 18 [1,3,0,16,8,15,14,0,12,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step135475 : Forces 17 181 17 [1,3,0,16,8,15,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159957⟩, step159958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135476 : Forces 17 181 17 [1,3,0,0,8,15,14,16,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step135477 : Forces 17 181 17 [1,3,0,0,8,15,14,0,12,9,10,16,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0d6106ac83543da932620e2d061482913c718838c2),(953,p 0x35ad10840b1c318818c2)] ?_
  decide +kernel

theorem step135478 : Forces 17 181 17 [1,3,0,0,8,15,14,0,12,9,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step107536 : Forces 17 181 16 [1,3,0,0,8,15,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135474⟩, step135475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135477⟩, step135478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135479 : Forces 17 181 17 [1,3,0,0,8,0,14,15,12,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135480 : Forces 17 181 17 [1,3,16,0,8,0,14,15,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step159959 : Forces 17 181 18 [1,3,0,16,8,0,14,15,12,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step159960 : Forces 17 181 18 [1,3,17,16,8,0,14,15,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step159961 : Forces 17 181 18 [1,3,0,16,8,17,14,15,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 11 31 ?_
  decide +kernel

theorem step159962 : Forces 17 181 18 [1,3,0,16,8,0,14,15,12,9,10,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step159963 : Forces 17 181 18 [1,3,0,16,8,0,14,15,12,9,10,0,17,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x19318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step135481 : Forces 17 181 17 [1,3,0,16,8,0,14,15,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step159959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159960⟩, True.intro⟩, True.intro⟩, step159961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159962⟩, step159963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135482 : Forces 17 181 17 [1,3,0,0,8,16,14,15,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x2185062c8314358918c41134618830c2),(167,p 0x42c98c58b1c318818c2),(1833,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step135483 : Forces 17 181 17 [1,3,0,0,8,0,14,15,12,9,10,16,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d58f6a8a92629134618830c2),(1429,p 0xe6b468c628b1c318818c2)] ?_
  decide +kernel

theorem step135484 : Forces 17 181 17 [1,3,0,0,8,0,14,15,12,9,10,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step107537 : Forces 17 181 16 [1,3,0,0,8,0,14,15,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135480⟩, step135481⟩, True.intro⟩, step135482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135483⟩, step135484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107538 : Forces 17 181 16 [1,3,0,0,8,0,14,0,12,9,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d58e6a86b5264b41ca92628f34618830c2),(171,p 0x8506b06b565ca41c88e628d2c518828c2),(684,p 0x1ad68942068c628b1c318818c2),(85,p 0x1ad68842068c628b1c318818c2),(256,p 0x63182108)] ?_
  decide +kernel

theorem step107539 : Forces 17 181 16 [1,3,0,0,8,0,14,0,12,9,10,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step87430 : Forces 17 181 15 [1,3,0,0,8,0,14,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107534⟩, step107535⟩, True.intro⟩, step107536⟩, True.intro⟩, step107537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107538⟩, step107539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87431 : Forces 17 181 15 [1,3,0,0,8,0,0,14,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(148,p 0x430a0c5906286b1231882ea92629134618830c2),(296,p 0x430a0c58e628631231882ea92629134618830c2),(223,p 0x7d9318b2278c628b1c318818c2),(1111,p 0x759318b2268c628b1c318818c2),(222,p 0x1d318c1e68c628b1c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step87432 : Forces 17 181 15 [1,3,0,0,8,0,0,0,12,9,10,14,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d58e6a8caea92628f34618830c2),(185,p 0x10a0d60d6acbaa88e628d2c518828c2),(185,p 0xd6b499e68c628b1c318818c2),(370,p 0xd6b489e68c628b1c318818c2)] ?_
  decide +kernel

theorem step87433 : Forces 17 181 15 [1,3,0,0,8,0,0,0,12,9,10,0,14,6,5,2] [] Required := by
  refine priced 10000 [(130,p 0x21418b1ec50d624caea94629134618830c2),(649,p 0x21398b1ac50c624baa990628f34518828c2),(390,p 0xc6309a278c628b1c318818c2),(260,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step71307 : Forces 17 181 14 [1,3,0,0,8,0,0,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87427⟩, step87428⟩, True.intro⟩, step87429⟩, step87430⟩, step87431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87432⟩, step87433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52331 : Forces 17 181 13 [1,3,0,0,8,0,0,0,12,9,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71307
  decide +kernel

theorem step52332 : Forces 17 181 13 [1,3,0,0,8,0,0,0,0,9,10,12,0,6,5,2] [] Required := by
  refine priced 10001 [(232,p 0x8506b0835641aa36cb2a9262913c718838c2),(46,p 0x8506b0835641aa36cb2a9262913c618830c2),(232,p 0x8506b0835641aa36caea92629134618830c2),(47,p 0x8506b0835639aa32cae990628f34618830c2),(185,p 0x35ad2a89e68c628b1c318818c2),(488,p 0xd6b49a278c63091c318818c2),(185,p 0x9a278c63091c318818c2),(464,p 0x1344739c2108)] ?_
  decide +kernel

theorem step52333 : Forces 17 181 13 [1,3,0,0,8,0,0,0,0,9,10,0,12,6,5,2] [] Required := by
  refine priced 9998 [(833,p 0x427316358a32baa990628f34518828c2),(278,p 0x19318b2e9a278c628b1c318818c2),(278,p 0x318c2a8a278c62891c318818c2)] ?_
  decide +kernel

end Pure17L181
