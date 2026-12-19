import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88410 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step88411 : Forces 17 181 15 [1,3,14,0,10,0,8,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step109556 : Forces 17 181 16 [1,3,0,14,10,0,8,0,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109557 : Forces 17 181 16 [1,3,15,14,10,0,8,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420318c)] ?_
  decide +kernel

theorem step109558 : Forces 17 181 16 [1,3,0,14,10,15,8,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2185062c83146592d0714830941442083c718838c2),(476,p 0x85b318b18c5174c941c420c24418820c2),(477,p 0x264210)] ?_
  decide +kernel

theorem step138317 : Forces 17 181 17 [1,3,0,14,10,0,8,15,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138318 : Forces 17 181 17 [1,3,16,14,10,0,8,15,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step138319 : Forces 17 181 17 [1,3,0,14,10,16,8,15,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step162225 : Forces 17 181 18 [1,3,0,14,10,0,8,15,16,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step162226 : Forces 17 181 18 [1,3,17,14,10,0,8,15,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step173921 : Forces 17 181 19 [1,3,0,14,10,17,8,15,16,12,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step173922 : Forces 17 181 19 [1,3,18,14,10,17,8,15,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173923 : Forces 17 181 19 [1,3,0,14,10,17,8,15,16,12,9,18,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step173924 : Forces 17 181 19 [1,3,0,14,10,17,8,15,16,12,9,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step162227 : Forces 17 181 18 [1,3,0,14,10,17,8,15,16,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step173921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173923⟩, step173924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173925 : Forces 17 181 19 [1,3,0,14,10,0,8,15,16,12,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173926 : Forces 17 181 19 [1,3,18,14,10,0,8,15,16,12,9,17,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173927 : Forces 17 181 19 [1,3,0,14,10,18,8,15,16,12,9,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step173928 : Forces 17 181 19 [1,3,0,14,10,0,8,15,16,12,9,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step162228 : Forces 17 181 18 [1,3,0,14,10,0,8,15,16,12,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173926⟩, True.intro⟩, True.intro⟩, step173927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162229 : Forces 17 181 18 [1,3,0,14,10,0,8,15,16,12,9,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 15 28 ?_
  decide +kernel

theorem step138320 : Forces 17 181 17 [1,3,0,14,10,0,8,15,16,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162226⟩, True.intro⟩, True.intro⟩, step162227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162228⟩, step162229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162230 : Forces 17 181 18 [1,3,0,14,10,0,8,15,0,12,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step162231 : Forces 17 181 18 [1,3,17,14,10,0,8,15,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162232 : Forces 17 181 18 [1,3,0,14,10,17,8,15,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step173929 : Forces 17 181 19 [1,3,0,14,10,0,8,15,17,12,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173930 : Forces 17 181 19 [1,3,18,14,10,0,8,15,17,12,9,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step177176 : Forces 17 181 20 [1,3,0,14,10,18,8,15,17,12,9,16,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177177 : Forces 17 181 20 [1,3,19,14,10,18,8,15,17,12,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step177178 : Forces 17 181 20 [1,3,0,14,10,18,8,15,17,12,9,16,19,6,5,2] [] Required := by
  refine collision 7 9 12 16 32 ?_
  decide +kernel

theorem step173931 : Forces 17 181 19 [1,3,0,14,10,18,8,15,17,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173932 : Forces 17 181 19 [1,3,0,14,10,0,8,15,17,12,9,16,18,6,5,2] [] Required := by
  refine collision 8 10 12 15 29 ?_
  decide +kernel

theorem step162233 : Forces 17 181 18 [1,3,0,14,10,0,8,15,17,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173930⟩, True.intro⟩, True.intro⟩, step173931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162234 : Forces 17 181 18 [1,3,0,14,10,0,8,15,0,12,9,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138321 : Forces 17 181 17 [1,3,0,14,10,0,8,15,0,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162231⟩, True.intro⟩, True.intro⟩, step162232⟩, True.intro⟩, True.intro⟩, step162233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138322 : Forces 17 181 17 [1,3,0,14,10,0,8,15,0,12,9,0,16,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x85062c731464b4a05a4e4c831439882c518828c2),(555,p 0xc98c59525281e318a1c318818c2),(1111,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step109559 : Forces 17 181 16 [1,3,0,14,10,0,8,15,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138318⟩, True.intro⟩, True.intro⟩, step138319⟩, True.intro⟩, True.intro⟩, step138320⟩, True.intro⟩, True.intro⟩, step138321⟩, step138322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138323 : Forces 17 181 17 [1,3,0,14,10,0,8,0,15,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138324 : Forces 17 181 17 [1,3,16,14,10,0,8,0,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(714,p 0x10ba6316318a2a4a0e4473143188),(357,p 0x85b318b18c515250722398a),(715,p 0x85b318b18c51325071e398a),(357,p 0x36c98c59121071e318a)] ?_
  decide +kernel

theorem step138325 : Forces 17 181 17 [1,3,0,14,10,16,8,0,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step138326 : Forces 17 181 17 [1,3,0,14,10,0,8,16,15,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step162235 : Forces 17 181 18 [1,3,0,14,10,0,8,0,15,12,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162236 : Forces 17 181 18 [1,3,17,14,10,0,8,0,15,12,9,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162237 : Forces 17 181 18 [1,3,0,14,10,17,8,0,15,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162238 : Forces 17 181 18 [1,3,0,14,10,0,8,17,15,12,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162239 : Forces 17 181 18 [1,3,0,14,10,0,8,0,15,12,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step138327 : Forces 17 181 17 [1,3,0,14,10,0,8,0,15,12,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162236⟩, True.intro⟩, True.intro⟩, step162237⟩, True.intro⟩, step162238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138328 : Forces 17 181 17 [1,3,0,14,10,0,8,0,15,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step109560 : Forces 17 181 16 [1,3,0,14,10,0,8,0,15,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138324⟩, True.intro⟩, True.intro⟩, step138325⟩, True.intro⟩, step138326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138327⟩, step138328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109561 : Forces 17 181 16 [1,3,0,14,10,0,8,0,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step109562 : Forces 17 181 16 [1,3,0,14,10,0,8,0,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88412 : Forces 17 181 15 [1,3,0,14,10,0,8,0,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109557⟩, True.intro⟩, True.intro⟩, step109558⟩, True.intro⟩, step109559⟩, step109560⟩, True.intro⟩, True.intro⟩, step109561⟩, step109562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88413 : Forces 17 181 15 [1,3,0,0,10,14,8,0,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c590628db25a0e2d061482913c718838c2),(476,p 0x759318b2a890838b1c318818c2),(477,p 0x1d318c2a890838b1c318818c2)] ?_
  decide +kernel

theorem step109563 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109564 : Forces 17 181 16 [1,3,15,0,10,0,8,14,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step138329 : Forces 17 181 17 [1,3,0,15,10,0,8,14,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step138330 : Forces 17 181 17 [1,3,16,15,10,0,8,14,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step162240 : Forces 17 181 18 [1,3,0,15,10,16,8,14,0,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162241 : Forces 17 181 18 [1,3,17,15,10,16,8,14,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162242 : Forces 17 181 18 [1,3,0,15,10,16,8,14,17,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step162243 : Forces 17 181 18 [1,3,0,15,10,16,8,14,0,12,9,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step162244 : Forces 17 181 18 [1,3,0,15,10,16,8,14,0,12,9,0,17,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cc58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step138331 : Forces 17 181 17 [1,3,0,15,10,16,8,14,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162242⟩, True.intro⟩, True.intro⟩, step162243⟩, step162244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162245 : Forces 17 181 18 [1,3,0,15,10,0,8,14,16,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step162246 : Forces 17 181 18 [1,3,17,15,10,0,8,14,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162247 : Forces 17 181 18 [1,3,0,15,10,17,8,14,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step162248 : Forces 17 181 18 [1,3,0,15,10,0,8,14,16,12,9,17,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step162249 : Forces 17 181 18 [1,3,0,15,10,0,8,14,16,12,9,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138332 : Forces 17 181 17 [1,3,0,15,10,0,8,14,16,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162246⟩, True.intro⟩, True.intro⟩, step162247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162248⟩, step162249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138333 : Forces 17 181 17 [1,3,0,15,10,0,8,14,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step138334 : Forces 17 181 17 [1,3,0,15,10,0,8,14,0,12,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109565 : Forces 17 181 16 [1,3,0,15,10,0,8,14,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138330⟩, True.intro⟩, True.intro⟩, step138331⟩, True.intro⟩, True.intro⟩, step138332⟩, True.intro⟩, True.intro⟩, step138333⟩, step138334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109566 : Forces 17 181 16 [1,3,0,0,10,15,8,14,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c831464c4a05a4e2d261492913c718838c2),(238,p 0x2164c62ca92940b1c318818c2),(238,p 0x1d64c62ca92940b1c318818c2),(477,p 0x759318b14948b1c318818c2)] ?_
  decide +kernel

theorem step109567 : Forces 17 181 16 [1,3,0,0,10,0,8,14,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step138335 : Forces 17 181 17 [1,3,0,0,10,0,8,14,0,12,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step138336 : Forces 17 181 17 [1,3,16,0,10,0,8,14,0,12,9,15,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106ac6b5464b4a0524e4c831478a41852082902),(715,p 0x35ad1294873182108),(2142,p 0x1294863182108)] ?_
  decide +kernel

theorem step162250 : Forces 17 181 18 [1,3,0,16,10,0,8,14,0,12,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step162251 : Forces 17 181 18 [1,3,17,16,10,0,8,14,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step162252 : Forces 17 181 18 [1,3,0,16,10,17,8,14,0,12,9,15,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x42835841ab20d51b312818938b4984a4a3c718838c2),(555,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173933 : Forces 17 181 19 [1,3,0,16,10,0,8,14,17,12,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173934 : Forces 17 181 19 [1,3,18,16,10,0,8,14,17,12,9,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173935 : Forces 17 181 19 [1,3,0,16,10,18,8,14,17,12,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step173936 : Forces 17 181 19 [1,3,0,16,10,0,8,14,17,12,9,15,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step162253 : Forces 17 181 18 [1,3,0,16,10,0,8,14,17,12,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173934⟩, True.intro⟩, True.intro⟩, step173935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162254 : Forces 17 181 18 [1,3,0,16,10,0,8,14,0,12,9,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step138337 : Forces 17 181 17 [1,3,0,16,10,0,8,14,0,12,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162251⟩, True.intro⟩, True.intro⟩, step162252⟩, True.intro⟩, True.intro⟩, step162253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138338 : Forces 17 181 17 [1,3,0,0,10,16,8,14,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step162255 : Forces 17 181 18 [1,3,0,0,10,0,8,14,16,12,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step162256 : Forces 17 181 18 [1,3,17,0,10,0,8,14,16,12,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step173937 : Forces 17 181 19 [1,3,0,17,10,0,8,14,16,12,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173938 : Forces 17 181 19 [1,3,18,17,10,0,8,14,16,12,9,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step173939 : Forces 17 181 19 [1,3,0,17,10,18,8,14,16,12,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step173940 : Forces 17 181 19 [1,3,0,17,10,0,8,14,16,12,9,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step162257 : Forces 17 181 18 [1,3,0,17,10,0,8,14,16,12,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173938⟩, True.intro⟩, True.intro⟩, step173939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162258 : Forces 17 181 18 [1,3,0,0,10,17,8,14,16,12,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x8506b0835641aa1ad4913c718838c2),(953,p 0x1cd68b1c318818c2)] ?_
  decide +kernel

theorem step162259 : Forces 17 181 18 [1,3,0,0,10,0,8,14,16,12,9,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138339 : Forces 17 181 17 [1,3,0,0,10,0,8,14,16,12,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162256⟩, step162257⟩, True.intro⟩, step162258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138340 : Forces 17 181 17 [1,3,0,0,10,0,8,14,0,12,9,15,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109568 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,12,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138336⟩, step138337⟩, True.intro⟩, step138338⟩, True.intro⟩, True.intro⟩, step138339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109569 : Forces 17 181 16 [1,3,0,0,10,0,8,14,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88414 : Forces 17 181 15 [1,3,0,0,10,0,8,14,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109564⟩, step109565⟩, True.intro⟩, step109566⟩, True.intro⟩, True.intro⟩, step109567⟩, True.intro⟩, True.intro⟩, step109568⟩, step109569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109570 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109571 : Forces 17 181 16 [1,3,15,0,10,0,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step138341 : Forces 17 181 17 [1,3,0,15,10,0,8,0,14,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138342 : Forces 17 181 17 [1,3,16,15,10,0,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step138343 : Forces 17 181 17 [1,3,0,15,10,16,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162260 : Forces 17 181 18 [1,3,0,15,10,0,8,16,14,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step162261 : Forces 17 181 18 [1,3,17,15,10,0,8,16,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162262 : Forces 17 181 18 [1,3,0,15,10,17,8,16,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step162263 : Forces 17 181 18 [1,3,0,15,10,0,8,16,14,12,9,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162264 : Forces 17 181 18 [1,3,0,15,10,0,8,16,14,12,9,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step138344 : Forces 17 181 17 [1,3,0,15,10,0,8,16,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162261⟩, True.intro⟩, True.intro⟩, step162262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162263⟩, step162264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138345 : Forces 17 181 17 [1,3,0,15,10,0,8,0,14,12,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step138346 : Forces 17 181 17 [1,3,0,15,10,0,8,0,14,12,9,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(1905,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step109572 : Forces 17 181 16 [1,3,0,15,10,0,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138342⟩, True.intro⟩, True.intro⟩, step138343⟩, True.intro⟩, step138344⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138345⟩, step138346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138347 : Forces 17 181 17 [1,3,0,0,10,15,8,0,14,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step138348 : Forces 17 181 17 [1,3,16,0,10,15,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step138349 : Forces 17 181 17 [1,3,0,16,10,15,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step138350 : Forces 17 181 17 [1,3,0,0,10,15,8,16,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x2185062c8314358918c4113c718838c2),(208,p 0x42c98c58b1c318818c2),(1042,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step138351 : Forces 17 181 17 [1,3,0,0,10,15,8,0,14,12,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step138352 : Forces 17 181 17 [1,3,0,0,10,15,8,0,14,12,9,0,16,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x85062c831435892e5a0e29061282913c618830c2),(3,p 0x64c62c990838b1c318818c2),(1,p 0x64c62c89083891c318818c2)] ?_
  decide +kernel

theorem step109573 : Forces 17 181 16 [1,3,0,0,10,15,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138348⟩, step138349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138351⟩, step138352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109574 : Forces 17 181 16 [1,3,0,0,10,0,8,15,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step138353 : Forces 17 181 17 [1,3,0,0,10,0,8,0,14,12,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step138354 : Forces 17 181 17 [1,3,16,0,10,0,8,0,14,12,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x8506b0835635aa2e520e4c831478a41852082902),(666,p 0x39ad22420e3c63142908),(2000,p 0x1084063182108)] ?_
  decide +kernel

theorem step138355 : Forces 17 181 17 [1,3,0,16,10,0,8,0,14,12,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step138356 : Forces 17 181 17 [1,3,0,0,10,16,8,0,14,12,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step138357 : Forces 17 181 17 [1,3,0,0,10,0,8,16,14,12,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step138358 : Forces 17 181 17 [1,3,0,0,10,0,8,0,14,12,9,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step109575 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,12,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138354⟩, step138355⟩, True.intro⟩, step138356⟩, True.intro⟩, step138357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109576 : Forces 17 181 16 [1,3,0,0,10,0,8,0,14,12,9,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step88415 : Forces 17 181 15 [1,3,0,0,10,0,8,0,14,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109571⟩, step109572⟩, True.intro⟩, step109573⟩, True.intro⟩, step109574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109575⟩, step109576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109577 : Forces 17 181 16 [1,3,0,0,10,0,8,0,0,12,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step109578 : Forces 17 181 16 [1,3,15,0,10,0,8,0,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step109579 : Forces 17 181 16 [1,3,0,15,10,0,8,0,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(455,p 0x10a0d60e6accae520e44831439882c518828c2),(303,p 0x6b5a55121071e318a1c318818c2),(454,p 0x4c842018c6)] ?_
  decide +kernel

theorem step109580 : Forces 17 181 16 [1,3,0,0,10,15,8,0,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step109581 : Forces 17 181 16 [1,3,0,0,10,0,8,15,0,12,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step138359 : Forces 17 181 17 [1,3,0,0,10,0,8,0,15,12,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step138360 : Forces 17 181 17 [1,3,16,0,10,0,8,0,15,12,9,14,0,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x8506b0835635aa2e520e4c831478a41852082902),(666,p 0x39ad22420e3c63142908),(2000,p 0x1084063182108)] ?_
  decide +kernel

theorem step162265 : Forces 17 181 18 [1,3,0,16,10,0,8,0,15,12,9,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step162266 : Forces 17 181 18 [1,3,17,16,10,0,8,0,15,12,9,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162267 : Forces 17 181 18 [1,3,0,16,10,17,8,0,15,12,9,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step162268 : Forces 17 181 18 [1,3,0,16,10,0,8,17,15,12,9,14,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step162269 : Forces 17 181 18 [1,3,0,16,10,0,8,0,15,12,9,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step138361 : Forces 17 181 17 [1,3,0,16,10,0,8,0,15,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162266⟩, True.intro⟩, True.intro⟩, step162267⟩, True.intro⟩, step162268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138362 : Forces 17 181 17 [1,3,0,0,10,16,8,0,15,12,9,14,0,6,5,2] [] Required := by
  refine priced 10006 [(417,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(1250,p 0xe6b4890838b1c318818c2)] ?_
  decide +kernel

theorem step138363 : Forces 17 181 17 [1,3,0,0,10,0,8,16,15,12,9,14,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8990628f2c518828c2),(715,p 0xd6b478c628b1c318818c2),(1428,p 0x18c61218c6)] ?_
  decide +kernel

theorem step138364 : Forces 17 181 17 [1,3,0,0,10,0,8,0,15,12,9,14,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step109582 : Forces 17 181 16 [1,3,0,0,10,0,8,0,15,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138360⟩, step138361⟩, True.intro⟩, step138362⟩, True.intro⟩, step138363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109583 : Forces 17 181 16 [1,3,0,0,10,0,8,0,0,12,9,14,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88416 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,12,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109578⟩, step109579⟩, True.intro⟩, step109580⟩, True.intro⟩, step109581⟩, step109582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88417 : Forces 17 181 15 [1,3,0,0,10,0,8,0,0,12,9,0,14,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x21418b1cc5195cb41c990628f2c518828c2),(1250,p 0xc98c5954c841c78c628b1c318818c2),(833,p 0xc98c59544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71430 : Forces 17 181 14 [1,3,0,0,10,0,8,0,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88411⟩, step88412⟩, True.intro⟩, step88413⟩, True.intro⟩, step88414⟩, step88415⟩, True.intro⟩, True.intro⟩, step88416⟩, step88417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52754 : Forces 17 181 13 [1,3,0,0,10,0,8,0,0,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71430
  decide +kernel

theorem step52755 : Forces 17 181 13 [1,3,0,0,10,0,8,0,0,0,9,12,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x8506b083566d95ca41c990628f34518828c2),(1539,p 0xaa6421018c61218c6),(769,p 0x2a990840631818c6)] ?_
  decide +kernel

theorem step52756 : Forces 17 181 13 [1,3,0,0,10,0,8,0,0,0,9,0,12,6,5,2] [] Required := by
  refine priced 9999 [(288,p 0x4283166d95cb41c990628f34518828c2),(36,p 0x427b166d95ca41c990628f34518828c2),(144,p 0x4273166d95ca41c990628f34518828c2),(287,p 0x4273166d95ca41c990628f2c518828c2),(36,p 0x4273166575ca41c890628d2c518828c2),(108,p 0x3263165d54c841c78e628b24318818c2),(360,p 0x63185d54c841c78e628b24318818c2),(72,p 0x63185d54c841c78e628b1c318818c2),(36,p 0x63185d544841c78c62891c318818c2),(72,p 0x63185d344841c78c62891c318818c2)] ?_
  decide +kernel

end Pure17L181
