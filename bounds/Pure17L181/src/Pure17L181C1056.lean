import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89722 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,8,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step89723 : Forces 17 181 15 [1,3,14,0,12,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step112300 : Forces 17 181 16 [1,3,0,14,12,0,9,0,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step112301 : Forces 17 181 16 [1,3,15,14,12,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step142007 : Forces 17 181 17 [1,3,0,14,12,15,9,0,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step142008 : Forces 17 181 17 [1,3,16,14,12,15,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c264210)] ?_
  decide +kernel

theorem step165159 : Forces 17 181 18 [1,3,0,14,12,15,9,16,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165160 : Forces 17 181 18 [1,3,17,14,12,15,9,16,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step165161 : Forces 17 181 18 [1,3,0,14,12,15,9,16,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step165162 : Forces 17 181 18 [1,3,0,14,12,15,9,16,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165163 : Forces 17 181 18 [1,3,0,14,12,15,9,16,0,8,10,0,17,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x64c62c52521c318818c2),(3334,p 0xc6304a52)] ?_
  decide +kernel

theorem step142009 : Forces 17 181 17 [1,3,0,14,12,15,9,16,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165161⟩, True.intro⟩, True.intro⟩, step165162⟩, step165163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142010 : Forces 17 181 17 [1,3,0,14,12,15,9,0,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142011 : Forces 17 181 17 [1,3,0,14,12,15,9,0,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step142012 : Forces 17 181 17 [1,3,0,14,12,15,9,0,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112302 : Forces 17 181 16 [1,3,0,14,12,15,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142009⟩, step142010⟩, True.intro⟩, True.intro⟩, step142011⟩, step142012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142013 : Forces 17 181 17 [1,3,0,14,12,0,9,15,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142014 : Forces 17 181 17 [1,3,16,14,12,0,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step165164 : Forces 17 181 18 [1,3,0,14,12,16,9,15,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165165 : Forces 17 181 18 [1,3,17,14,12,16,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step165166 : Forces 17 181 18 [1,3,0,14,12,16,9,15,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165167 : Forces 17 181 18 [1,3,0,14,12,16,9,15,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938b4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step165168 : Forces 17 181 18 [1,3,0,14,12,16,9,15,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step142015 : Forces 17 181 17 [1,3,0,14,12,16,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165166⟩, True.intro⟩, True.intro⟩, step165167⟩, step165168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142016 : Forces 17 181 17 [1,3,0,14,12,0,9,15,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142017 : Forces 17 181 17 [1,3,0,14,12,0,9,15,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step142018 : Forces 17 181 17 [1,3,0,14,12,0,9,15,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e4c831439882c518828c2),(1250,p 0xc98c59525281e318a1c318818c2),(833,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step112303 : Forces 17 181 16 [1,3,0,14,12,0,9,15,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142014⟩, True.intro⟩, True.intro⟩, step142015⟩, True.intro⟩, True.intro⟩, step142016⟩, True.intro⟩, True.intro⟩, step142017⟩, step142018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142019 : Forces 17 181 17 [1,3,0,14,12,0,9,0,15,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step142020 : Forces 17 181 17 [1,3,16,14,12,0,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step165169 : Forces 17 181 18 [1,3,0,14,12,16,9,0,15,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step165170 : Forces 17 181 18 [1,3,17,14,12,16,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x216cc62c631454941c420c),(1,p 0x859318b26420e)] ?_
  decide +kernel

theorem step165171 : Forces 17 181 18 [1,3,0,14,12,16,9,17,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step165172 : Forces 17 181 18 [1,3,0,14,12,16,9,0,15,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4992d0714830941442083c718838c2),(1177,p 0x842018c6)] ?_
  decide +kernel

theorem step165173 : Forces 17 181 18 [1,3,0,14,12,16,9,0,15,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step142021 : Forces 17 181 17 [1,3,0,14,12,16,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165172⟩, step165173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165174 : Forces 17 181 18 [1,3,0,14,12,0,9,16,15,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step165175 : Forces 17 181 18 [1,3,17,14,12,0,9,16,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step165176 : Forces 17 181 18 [1,3,0,14,12,17,9,16,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step165177 : Forces 17 181 18 [1,3,0,14,12,0,9,16,15,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step165178 : Forces 17 181 18 [1,3,0,14,12,0,9,16,15,8,10,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step142022 : Forces 17 181 17 [1,3,0,14,12,0,9,16,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165175⟩, True.intro⟩, True.intro⟩, step165176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165177⟩, step165178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142023 : Forces 17 181 17 [1,3,0,14,12,0,9,0,15,8,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step142024 : Forces 17 181 17 [1,3,0,14,12,0,9,0,15,8,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(128,p 0x85062c83143989325a0e549314418834618830c2),(385,p 0x84e62c6b1431892e520e44731439882c518828c2),(1666,p 0xc98c59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step112304 : Forces 17 181 16 [1,3,0,14,12,0,9,0,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142020⟩, True.intro⟩, True.intro⟩, step142021⟩, True.intro⟩, step142022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142023⟩, step142024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112305 : Forces 17 181 16 [1,3,0,14,12,0,9,0,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 10005 [(345,p 0x2141ac20d58f6a8cae5a0e4c8314398834618830c2),(345,p 0x2141ac20d58e6a8cae5a0e4c8314398834518828c2),(2413,p 0x990840631818c6)] ?_
  decide +kernel

theorem step112306 : Forces 17 181 16 [1,3,0,14,12,0,9,0,0,8,10,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89724 : Forces 17 181 15 [1,3,0,14,12,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112301⟩, True.intro⟩, True.intro⟩, step112302⟩, True.intro⟩, step112303⟩, step112304⟩, True.intro⟩, True.intro⟩, step112305⟩, step112306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89725 : Forces 17 181 15 [1,3,0,0,12,14,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c590628db25a0e2d061482913c718838c2),(513,p 0x1d318c2a890838b1c318818c2),(256,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step112307 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112308 : Forces 17 181 16 [1,3,15,0,12,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step142025 : Forces 17 181 17 [1,3,0,15,12,0,9,14,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142026 : Forces 17 181 17 [1,3,16,15,12,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step165179 : Forces 17 181 18 [1,3,0,15,12,16,9,14,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165180 : Forces 17 181 18 [1,3,17,15,12,16,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step165181 : Forces 17 181 18 [1,3,0,15,12,16,9,14,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165182 : Forces 17 181 18 [1,3,0,15,12,16,9,14,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step165183 : Forces 17 181 18 [1,3,0,15,12,16,9,14,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step142027 : Forces 17 181 17 [1,3,0,15,12,16,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165181⟩, True.intro⟩, True.intro⟩, step165182⟩, step165183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165184 : Forces 17 181 18 [1,3,0,15,12,0,9,14,16,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step165185 : Forces 17 181 18 [1,3,17,15,12,0,9,14,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 48 ?_
  decide +kernel

theorem step165186 : Forces 17 181 18 [1,3,0,15,12,17,9,14,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step165187 : Forces 17 181 18 [1,3,0,15,12,0,9,14,16,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step165188 : Forces 17 181 18 [1,3,0,15,12,0,9,14,16,8,10,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step142028 : Forces 17 181 17 [1,3,0,15,12,0,9,14,16,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165185⟩, True.intro⟩, True.intro⟩, step165186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165187⟩, step165188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165189 : Forces 17 181 18 [1,3,0,15,12,0,9,14,0,8,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165190 : Forces 17 181 18 [1,3,17,15,12,0,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step165191 : Forces 17 181 18 [1,3,0,15,12,17,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step165192 : Forces 17 181 18 [1,3,0,15,12,0,9,14,17,8,10,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step165193 : Forces 17 181 18 [1,3,0,15,12,0,9,14,0,8,10,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142029 : Forces 17 181 17 [1,3,0,15,12,0,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165190⟩, True.intro⟩, True.intro⟩, step165191⟩, True.intro⟩, True.intro⟩, step165192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142030 : Forces 17 181 17 [1,3,0,15,12,0,9,14,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112309 : Forces 17 181 16 [1,3,0,15,12,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142026⟩, True.intro⟩, True.intro⟩, step142027⟩, True.intro⟩, True.intro⟩, step142028⟩, True.intro⟩, True.intro⟩, step142029⟩, step142030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142031 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142032 : Forces 17 181 17 [1,3,16,0,12,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step165194 : Forces 17 181 18 [1,3,0,16,12,15,9,14,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165195 : Forces 17 181 18 [1,3,17,16,12,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step165196 : Forces 17 181 18 [1,3,0,16,12,15,9,14,17,8,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1ac48c620630e3c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step165197 : Forces 17 181 18 [1,3,0,16,12,15,9,14,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165198 : Forces 17 181 18 [1,3,0,16,12,15,9,14,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step142033 : Forces 17 181 17 [1,3,0,16,12,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165196⟩, True.intro⟩, True.intro⟩, step165197⟩, step165198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142034 : Forces 17 181 17 [1,3,0,0,12,15,9,14,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142035 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x10a0d6106ac83546cc4a05a4e2d261492913c718838c2),(555,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step142036 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112310 : Forces 17 181 16 [1,3,0,0,12,15,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142032⟩, step142033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142034⟩, True.intro⟩, True.intro⟩, step142035⟩, step142036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112311 : Forces 17 181 16 [1,3,0,0,12,0,9,14,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112312 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 80 [(3,p 0x2141ac20d5906a8c98940b49ca90629134618830c2),(2,p 0x2141ac20d58e6a8c96940b49c990628f2c518828c2),(1,p 0x1ad68a4a478c62891c318818c2),(3,p 0x6b5a25290c63091c318818c2),(14,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step112313 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,8,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89726 : Forces 17 181 15 [1,3,0,0,12,0,9,14,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112308⟩, step112309⟩, True.intro⟩, step112310⟩, True.intro⟩, True.intro⟩, step112311⟩, True.intro⟩, True.intro⟩, step112312⟩, step112313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112314 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step112315 : Forces 17 181 16 [1,3,15,0,12,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step142037 : Forces 17 181 17 [1,3,0,15,12,0,9,0,14,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step142038 : Forces 17 181 17 [1,3,16,15,12,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ec98c59321071e318a)] ?_
  decide +kernel

theorem step165199 : Forces 17 181 18 [1,3,0,15,12,16,9,0,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step165200 : Forces 17 181 18 [1,3,17,15,12,16,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step177379 : Forces 17 181 20 [1,3,0,15,12,16,9,17,14,8,10,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177380 : Forces 17 181 20 [1,3,19,15,12,16,9,17,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step177381 : Forces 17 181 20 [1,3,0,15,12,16,9,17,14,8,10,19,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step177382 : Forces 17 181 20 [1,3,0,15,12,16,9,17,14,8,10,0,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step174909 : Forces 17 181 19 [1,3,0,15,12,16,9,17,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177381⟩, step177382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165201 : Forces 17 181 18 [1,3,0,15,12,16,9,17,14,8,10,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174909
  decide +kernel

theorem step165202 : Forces 17 181 18 [1,3,0,15,12,16,9,0,14,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step165203 : Forces 17 181 18 [1,3,0,15,12,16,9,0,14,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step142039 : Forces 17 181 17 [1,3,0,15,12,16,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165202⟩, step165203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165204 : Forces 17 181 18 [1,3,0,15,12,0,9,16,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step165205 : Forces 17 181 18 [1,3,17,15,12,0,9,16,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step165206 : Forces 17 181 18 [1,3,0,15,12,17,9,16,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step165207 : Forces 17 181 18 [1,3,0,15,12,0,9,16,14,8,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step165208 : Forces 17 181 18 [1,3,0,15,12,0,9,16,14,8,10,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step142040 : Forces 17 181 17 [1,3,0,15,12,0,9,16,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165205⟩, True.intro⟩, True.intro⟩, step165206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165207⟩, step165208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165209 : Forces 17 181 18 [1,3,0,15,12,0,9,0,14,8,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step165210 : Forces 17 181 18 [1,3,17,15,12,0,9,0,14,8,10,16,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 48 ?_
  decide +kernel

theorem step165211 : Forces 17 181 18 [1,3,0,15,12,17,9,0,14,8,10,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step165212 : Forces 17 181 18 [1,3,0,15,12,0,9,17,14,8,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165213 : Forces 17 181 18 [1,3,0,15,12,0,9,0,14,8,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step142041 : Forces 17 181 17 [1,3,0,15,12,0,9,0,14,8,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165210⟩, True.intro⟩, True.intro⟩, step165211⟩, True.intro⟩, step165212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142042 : Forces 17 181 17 [1,3,0,15,12,0,9,0,14,8,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112316 : Forces 17 181 16 [1,3,0,15,12,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142038⟩, True.intro⟩, True.intro⟩, step142039⟩, True.intro⟩, step142040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142041⟩, step142042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112317 : Forces 17 181 16 [1,3,0,0,12,15,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x2185062c8314398932620e2d061482913c718838c2),(223,p 0x85b318b18c515250710830d24418820c2),(222,p 0x2164c62c990838b1c318818c2),(1000,p 0x1d64c62c890838b1c318818c2)] ?_
  decide +kernel

theorem step142043 : Forces 17 181 17 [1,3,0,0,12,0,9,15,14,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step142044 : Forces 17 181 17 [1,3,16,0,12,0,9,15,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step165214 : Forces 17 181 18 [1,3,0,16,12,0,9,15,14,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step165215 : Forces 17 181 18 [1,3,17,16,12,0,9,15,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step165216 : Forces 17 181 18 [1,3,0,16,12,17,9,15,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step165217 : Forces 17 181 18 [1,3,0,16,12,0,9,15,14,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step165218 : Forces 17 181 18 [1,3,0,16,12,0,9,15,14,8,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step142045 : Forces 17 181 17 [1,3,0,16,12,0,9,15,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165215⟩, True.intro⟩, True.intro⟩, step165216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165217⟩, step165218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142046 : Forces 17 181 17 [1,3,0,0,12,16,9,15,14,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step142047 : Forces 17 181 17 [1,3,0,0,12,0,9,15,14,8,10,16,0,6,5,2] [] Required := by
  refine priced 9998 [(308,p 0x42835841ab20d50d6a4a92629134618830c2),(307,p 0x2141ac20d58e6a8990628f34518828c2),(462,p 0x35ad0c63091c318818c2),(1846,p 0x18c61218c6)] ?_
  decide +kernel

theorem step142048 : Forces 17 181 17 [1,3,0,0,12,0,9,15,14,8,10,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step112318 : Forces 17 181 16 [1,3,0,0,12,0,9,15,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142044⟩, step142045⟩, True.intro⟩, step142046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142047⟩, step142048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112319 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,8,10,15,0,6,5,2] [] Required := by
  refine priced 10000 [(308,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(307,p 0x10a0d60f6ac6b545cb41c990628f2c518828c2),(770,p 0x6b5a21080c63091c318818c2),(307,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step112320 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,8,10,0,15,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x109cc58d62863125cb41c990628f34518828c2),(595,p 0x109cc58d62863125ca41c990628f34518828c2),(119,p 0x109cc58d62863125ca41c990628f2c518828c2),(238,p 0x3263164c841c78c628b1c318818c2),(119,p 0x63184c841c78c628b1c318818c2),(239,p 0x631844841c78c62891c318818c2)] ?_
  decide +kernel

theorem step89727 : Forces 17 181 15 [1,3,0,0,12,0,9,0,14,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112315⟩, step112316⟩, True.intro⟩, step112317⟩, True.intro⟩, step112318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112319⟩, step112320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89728 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,8,10,14,0,6,5,2] [] Required := by
  refine priced 9997 [(357,p 0x42835841ab20d51b64b41ca9262913c618830c2),(357,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(357,p 0x1321080c63091c318818c2),(715,p 0x26421018c61218c6),(357,p 0x990840631818c6)] ?_
  decide +kernel

theorem step89729 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,8,10,0,14,6,5,2] [] Required := by
  refine priced 10004 [(505,p 0x21418b1cc5195cb41ca90628f34618830c2),(152,p 0x21398b1ac5195cb41c990628f2c518828c2),(101,p 0x1f358b18c5175ca41c88e628d2c518828c2),(454,p 0x18c6154c841c78c628b1c318818c2),(101,p 0x18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step71594 : Forces 17 181 14 [1,3,0,0,12,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89723⟩, step89724⟩, True.intro⟩, step89725⟩, True.intro⟩, step89726⟩, step89727⟩, True.intro⟩, True.intro⟩, step89728⟩, step89729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53327 : Forces 17 181 13 [1,3,0,0,12,0,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71594
  decide +kernel

theorem step53328 : Forces 17 181 13 [1,3,0,0,0,12,9,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(185,p 0x861418b20c51b64c41c5a0c5513c718838c2),(185,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(556,p 0x85d318b18c51754941c420c3cd24418820c2),(370,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step89730 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,8,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step89731 : Forces 17 181 15 [1,3,14,0,0,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step112321 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step112322 : Forces 17 181 16 [1,3,15,14,0,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step142049 : Forces 17 181 17 [1,3,0,14,15,0,9,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142050 : Forces 17 181 17 [1,3,16,14,15,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step165219 : Forces 17 181 18 [1,3,0,14,15,16,9,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165220 : Forces 17 181 18 [1,3,17,14,15,16,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165221 : Forces 17 181 18 [1,3,0,14,15,16,9,12,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step177383 : Forces 17 181 20 [1,3,0,14,15,16,9,12,0,8,10,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177384 : Forces 17 181 20 [1,3,19,14,15,16,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step177385 : Forces 17 181 20 [1,3,0,14,15,16,9,12,19,8,10,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step177386 : Forces 17 181 20 [1,3,0,14,15,16,9,12,0,8,10,17,19,6,5,2] [] Required := by
  refine collision 5 7 12 14 25 ?_
  decide +kernel

theorem step174910 : Forces 17 181 19 [1,3,0,14,15,16,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165222 : Forces 17 181 18 [1,3,0,14,15,16,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174910
  decide +kernel

theorem step165223 : Forces 17 181 18 [1,3,0,14,15,16,9,12,0,8,10,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step142051 : Forces 17 181 17 [1,3,0,14,15,16,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165221⟩, True.intro⟩, True.intro⟩, step165222⟩, step165223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142052 : Forces 17 181 17 [1,3,0,14,15,0,9,12,16,8,10,0,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x4309ec58d62863124c831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(1112,p 0xc630318c)] ?_
  decide +kernel

theorem step142053 : Forces 17 181 17 [1,3,0,14,15,0,9,12,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0d6106ac835464c4a05a4e548314418834618830c2),(208,p 0x10a0d6106ac735464b4a05a4e4c831439882c518828c2),(417,p 0x1ad6894a4318c1c318818c2),(1875,p 0x12948631818c6)] ?_
  decide +kernel

theorem step142054 : Forces 17 181 17 [1,3,0,14,15,0,9,12,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112323 : Forces 17 181 16 [1,3,0,14,15,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142050⟩, True.intro⟩, True.intro⟩, step142051⟩, True.intro⟩, True.intro⟩, step142052⟩, True.intro⟩, True.intro⟩, step142053⟩, step142054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142055 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step142056 : Forces 17 181 17 [1,3,16,14,0,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step165224 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165225 : Forces 17 181 18 [1,3,17,14,16,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165226 : Forces 17 181 18 [1,3,0,14,16,15,9,12,17,8,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step177387 : Forces 17 181 20 [1,3,0,14,16,15,9,12,0,8,10,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177388 : Forces 17 181 20 [1,3,19,14,16,15,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step177389 : Forces 17 181 20 [1,3,0,14,16,15,9,12,19,8,10,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step177390 : Forces 17 181 20 [1,3,0,14,16,15,9,12,0,8,10,17,19,6,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step174911 : Forces 17 181 19 [1,3,0,14,16,15,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165227 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174911
  decide +kernel

theorem step165228 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142057 : Forces 17 181 17 [1,3,0,14,16,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165226⟩, True.intro⟩, True.intro⟩, step165227⟩, step165228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142058 : Forces 17 181 17 [1,3,0,14,0,15,9,12,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142059 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x10a0d6106ac835464c4a05a4e292622414834618830c2),(953,p 0x2135ac2e525025271e294824418820c2),(159,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142060 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c731464b4a05a4e25262239482c518828c2),(714,p 0x366316318a2e525025271e294824418820c2),(477,p 0x18c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step112324 : Forces 17 181 16 [1,3,0,14,0,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142056⟩, True.intro⟩, step142057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142058⟩, True.intro⟩, True.intro⟩, step142059⟩, step142060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112325 : Forces 17 181 16 [1,3,0,14,0,0,9,12,15,8,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(222,p 0x8613d8b1ac50c6249a239482c518828c2),(445,p 0x861358b18c50c6249a239482c518828c2),(333,p 0x42d98c58c62889e314824418820c2),(333,p 0x42d98c58c62889a294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step112326 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac1ed58d6a8c96940b49c9a239482c518828c2),(555,p 0x84d6b0b94940949c89e294824418820c2),(556,p 0x6b5a25291a294a1c318818c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step112327 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,8,10,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89732 : Forces 17 181 15 [1,3,0,14,0,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112322⟩, True.intro⟩, step112323⟩, step112324⟩, True.intro⟩, True.intro⟩, step112325⟩, True.intro⟩, True.intro⟩, step112326⟩, step112327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112328 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112329 : Forces 17 181 16 [1,3,15,0,14,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step142061 : Forces 17 181 17 [1,3,0,15,14,0,9,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142062 : Forces 17 181 17 [1,3,16,15,14,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step165229 : Forces 17 181 18 [1,3,0,15,14,16,9,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165230 : Forces 17 181 18 [1,3,17,15,14,16,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165231 : Forces 17 181 18 [1,3,0,15,14,16,9,12,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step177391 : Forces 17 181 20 [1,3,0,15,14,16,9,12,0,8,10,17,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step177392 : Forces 17 181 20 [1,3,19,15,14,16,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 37 ?_
  decide +kernel

theorem step177393 : Forces 17 181 20 [1,3,0,15,14,16,9,12,19,8,10,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step177394 : Forces 17 181 20 [1,3,0,15,14,16,9,12,0,8,10,17,19,6,5,2] [] Required := by
  refine collision 4 6 12 15 30 ?_
  decide +kernel

theorem step174912 : Forces 17 181 19 [1,3,0,15,14,16,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step177391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165232 : Forces 17 181 18 [1,3,0,15,14,16,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174912
  decide +kernel

theorem step165233 : Forces 17 181 18 [1,3,0,15,14,16,9,12,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step142063 : Forces 17 181 17 [1,3,0,15,14,16,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165231⟩, True.intro⟩, True.intro⟩, step165232⟩, step165233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142064 : Forces 17 181 17 [1,3,0,15,14,0,9,12,16,8,10,0,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x4309ec58d62863124c831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(1112,p 0xc630318c)] ?_
  decide +kernel

theorem step142065 : Forces 17 181 17 [1,3,0,15,14,0,9,12,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0d6106ac835464c4a05a4e548314418834618830c2),(208,p 0x10a0d6106ac735464b4a05a4e4c831439882c518828c2),(417,p 0x1ad6894a4318c1c318818c2),(1875,p 0x12948631818c6)] ?_
  decide +kernel

theorem step142066 : Forces 17 181 17 [1,3,0,15,14,0,9,12,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112330 : Forces 17 181 16 [1,3,0,15,14,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142062⟩, True.intro⟩, True.intro⟩, step142063⟩, True.intro⟩, True.intro⟩, step142064⟩, True.intro⟩, True.intro⟩, step142065⟩, step142066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142067 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142068 : Forces 17 181 17 [1,3,16,0,14,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step165234 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165235 : Forces 17 181 18 [1,3,17,16,14,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165236 : Forces 17 181 18 [1,3,0,16,14,15,9,12,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step165237 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d519312818938b4984a4a3c618830c2),(858,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step165238 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142069 : Forces 17 181 17 [1,3,0,16,14,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165236⟩, True.intro⟩, True.intro⟩, step165237⟩, step165238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142070 : Forces 17 181 17 [1,3,0,0,14,15,9,12,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142071 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x10a0d6106ac835464c4a0624e292612929134618830c2),(1,p 0x35ad1294891c318818c2),(2,p 0x1294891c318818c2)] ?_
  decide +kernel

theorem step142072 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112331 : Forces 17 181 16 [1,3,0,0,14,15,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142068⟩, step142069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142070⟩, True.intro⟩, True.intro⟩, step142071⟩, step142072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112332 : Forces 17 181 16 [1,3,0,0,14,0,9,12,15,8,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step112333 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 80 [(3,p 0x2141ac20d5906a8c98940b49ca90629134618830c2),(2,p 0x2141ac20d58e6a8c96940b49c990628f2c518828c2),(1,p 0x1ad68a4a478c62891c318818c2),(3,p 0x6b5a25290c63091c318818c2),(14,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step112334 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,8,10,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89733 : Forces 17 181 15 [1,3,0,0,14,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112329⟩, step112330⟩, True.intro⟩, step112331⟩, True.intro⟩, True.intro⟩, step112332⟩, True.intro⟩, True.intro⟩, step112333⟩, step112334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89734 : Forces 17 181 15 [1,3,0,0,0,14,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x430a0c590628c98940b49c524c4d134618830c2),(741,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(370,p 0x6cc6304a522c91c318818c2),(371,p 0x318c162108),(370,p 0x162108)] ?_
  decide +kernel

theorem step89735 : Forces 17 181 15 [1,3,0,0,0,0,9,12,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step89736 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,8,10,14,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x4283583dab1ad5192d2816939344f2c518828c2),(769,p 0x35ad12948f2c91c318818c2),(770,p 0x25291a59218c6),(769,p 0x6962108)] ?_
  decide +kernel

theorem step89737 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,8,10,0,14,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x318c12948d2c91c318818c2),(6667,p 0x18c6094a46962108)] ?_
  decide +kernel

theorem step71595 : Forces 17 181 14 [1,3,0,0,0,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89731⟩, step89732⟩, step89733⟩, step89734⟩, True.intro⟩, True.intro⟩, step89735⟩, True.intro⟩, True.intro⟩, step89736⟩, step89737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53329 : Forces 17 181 13 [1,3,0,0,0,0,9,12,0,8,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71595
  decide +kernel

theorem step53330 : Forces 17 181 13 [1,3,0,0,0,0,9,0,12,8,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x861418b20c50e624c9883975513c718838c2),(702,p 0x42d98c58c628a92838f3cb24418820c2),(175,p 0x1b318c10840d2c91c318818c2),(351,p 0x162108)] ?_
  decide +kernel

theorem step53331 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,8,10,12,0,6,5,2] [] Required := by
  refine priced 9998 [(55,p 0x8506b0835641aa3ac9883974d13c718838c2),(55,p 0x8506b0835641aa32c9683954513c618830c2),(83,p 0x8506b0835639aa32c96839544f34518828c2),(468,p 0x8506b0835639aa32b94839344f34518828c2),(413,p 0x35ad2a890838f2c91c318818c2),(1708,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53332 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,8,10,0,12,6,5,2] [] Required := by
  refine collision 9 11 12 14 18 ?_
  decide +kernel

theorem step53333 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,8,0,10,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
