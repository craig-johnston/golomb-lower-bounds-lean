import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87514 : Forces 17 181 15 [1,3,0,0,8,0,12,0,0,10,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step87515 : Forces 17 181 15 [1,3,14,0,8,0,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step107659 : Forces 17 181 16 [1,3,0,14,8,0,12,0,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step107660 : Forces 17 181 16 [1,3,15,14,8,0,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step107661 : Forces 17 181 16 [1,3,0,14,8,15,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x2185062c83146592d0714830941442083c718838c2),(555,p 0x74c630aa2420e1c318818c2),(556,p 0x264210)] ?_
  decide +kernel

theorem step135605 : Forces 17 181 17 [1,3,0,14,8,0,12,15,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step135606 : Forces 17 181 17 [1,3,16,14,8,0,12,15,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135607 : Forces 17 181 17 [1,3,0,14,8,16,12,15,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(167,p 0x861418b20c519312816938a4984a4a3c718838c2),(500,p 0x430a0c58d628c96940b49c4a4c34618830c2),(166,p 0x216cc62c63145ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step160024 : Forces 17 181 18 [1,3,0,14,8,0,12,15,16,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step160025 : Forces 17 181 18 [1,3,17,14,8,0,12,15,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step173140 : Forces 17 181 19 [1,3,0,14,8,17,12,15,16,10,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step173141 : Forces 17 181 19 [1,3,18,14,8,17,12,15,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step173142 : Forces 17 181 19 [1,3,0,14,8,17,12,15,16,10,9,18,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step173143 : Forces 17 181 19 [1,3,0,14,8,17,12,15,16,10,9,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step160026 : Forces 17 181 18 [1,3,0,14,8,17,12,15,16,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step173140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173142⟩, step173143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160027 : Forces 17 181 18 [1,3,0,14,8,0,12,15,16,10,9,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step160028 : Forces 17 181 18 [1,3,0,14,8,0,12,15,16,10,9,0,17,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x109cc58d62863124c8314398834518828c2),(1,p 0x19318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step135608 : Forces 17 181 17 [1,3,0,14,8,0,12,15,16,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160025⟩, True.intro⟩, True.intro⟩, step160026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160027⟩, step160028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135609 : Forces 17 181 17 [1,3,0,14,8,0,12,15,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(112,p 0x10a0d6106ac7b5464c4a05a4e54931441883c718838c2),(113,p 0x10a0d6106ac735464c4a05a4e54931441883c618830c2),(674,p 0x8506b0735664b4a0524e44831439882c518828c2),(786,p 0x12948631818c6)] ?_
  decide +kernel

theorem step135610 : Forces 17 181 17 [1,3,0,14,8,0,12,15,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step107662 : Forces 17 181 16 [1,3,0,14,8,0,12,15,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135606⟩, True.intro⟩, True.intro⟩, step135607⟩, True.intro⟩, True.intro⟩, step135608⟩, True.intro⟩, True.intro⟩, step135609⟩, step135610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135611 : Forces 17 181 17 [1,3,0,14,8,0,12,0,15,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step135612 : Forces 17 181 17 [1,3,16,14,8,0,12,0,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160029 : Forces 17 181 18 [1,3,0,14,8,16,12,0,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step160030 : Forces 17 181 18 [1,3,17,14,8,16,12,0,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step173144 : Forces 17 181 19 [1,3,0,14,8,16,12,17,15,10,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step173145 : Forces 17 181 19 [1,3,18,14,8,16,12,17,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 32 ?_
  decide +kernel

theorem step173146 : Forces 17 181 19 [1,3,0,14,8,16,12,17,15,10,9,18,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83543c718838c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step173147 : Forces 17 181 19 [1,3,0,14,8,16,12,17,15,10,9,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step160031 : Forces 17 181 18 [1,3,0,14,8,16,12,17,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step173144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173146⟩, step173147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160032 : Forces 17 181 18 [1,3,0,14,8,16,12,0,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step160033 : Forces 17 181 18 [1,3,0,14,8,16,12,0,15,10,9,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step135613 : Forces 17 181 17 [1,3,0,14,8,16,12,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160032⟩, step160033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160034 : Forces 17 181 18 [1,3,0,14,8,0,12,16,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step160035 : Forces 17 181 18 [1,3,17,14,8,0,12,16,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step160036 : Forces 17 181 18 [1,3,0,14,8,17,12,16,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160037 : Forces 17 181 18 [1,3,0,14,8,0,12,16,15,10,9,17,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735644831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step160038 : Forces 17 181 18 [1,3,0,14,8,0,12,16,15,10,9,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step135614 : Forces 17 181 17 [1,3,0,14,8,0,12,16,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160035⟩, True.intro⟩, True.intro⟩, step160036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160037⟩, step160038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135615 : Forces 17 181 17 [1,3,0,14,8,0,12,0,15,10,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step135616 : Forces 17 181 17 [1,3,0,14,8,0,12,0,15,10,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 14 22 ?_
  decide +kernel

theorem step107663 : Forces 17 181 16 [1,3,0,14,8,0,12,0,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135612⟩, True.intro⟩, True.intro⟩, step135613⟩, True.intro⟩, step135614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135615⟩, step135616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107664 : Forces 17 181 16 [1,3,0,14,8,0,12,0,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(778,p 0x10a0d60e6accae520e44831439882c518828c2),(444,p 0x6b5a55121071e318a1c318818c2),(445,p 0x4c8420318c)] ?_
  decide +kernel

theorem step107665 : Forces 17 181 16 [1,3,0,14,8,0,12,0,0,10,9,0,15,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x109cc58d628cae520e4c8314398834518828c2),(1,p 0x32631655121071e318a1c318818c2)] ?_
  decide +kernel

theorem step87516 : Forces 17 181 15 [1,3,0,14,8,0,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107660⟩, True.intro⟩, True.intro⟩, step107661⟩, True.intro⟩, step107662⟩, step107663⟩, True.intro⟩, True.intro⟩, step107664⟩, step107665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87517 : Forces 17 181 15 [1,3,0,0,8,14,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 9994 [(194,p 0x430a0c590628eb25a0e2d061482913c718838c2),(97,p 0x430a0c590628db25a0e2d061482913c718838c2),(97,p 0x430a0c58f628cb25a0e2d061482913c718838c2),(97,p 0x430a0c58f628cb25a0e29061282913c618830c2),(486,p 0x759318b2a890838b1c318818c2),(485,p 0x1d318c2a890838b1c318818c2)] ?_
  decide +kernel

theorem step107666 : Forces 17 181 16 [1,3,0,0,8,0,12,14,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step107667 : Forces 17 181 16 [1,3,15,0,8,0,12,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step135617 : Forces 17 181 17 [1,3,0,15,8,0,12,14,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step135618 : Forces 17 181 17 [1,3,16,15,8,0,12,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160039 : Forces 17 181 18 [1,3,0,15,8,16,12,14,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step160040 : Forces 17 181 18 [1,3,17,15,8,16,12,14,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step160041 : Forces 17 181 18 [1,3,0,15,8,16,12,14,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step160042 : Forces 17 181 18 [1,3,0,15,8,16,12,14,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step160043 : Forces 17 181 18 [1,3,0,15,8,16,12,14,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step135619 : Forces 17 181 17 [1,3,0,15,8,16,12,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160041⟩, True.intro⟩, True.intro⟩, step160042⟩, step160043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135620 : Forces 17 181 17 [1,3,0,15,8,0,12,14,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step135621 : Forces 17 181 17 [1,3,0,15,8,0,12,14,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(112,p 0x10a0d6106ac7b5464c4a05a4e54931441883c718838c2),(113,p 0x10a0d6106ac735464c4a05a4e54931441883c618830c2),(674,p 0x8506b0735664b4a0524e44831439882c518828c2),(786,p 0x12948631818c6)] ?_
  decide +kernel

theorem step135622 : Forces 17 181 17 [1,3,0,15,8,0,12,14,0,10,9,0,16,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x84f62c6b1464b4a0524e44831439882c518828c2),(833,p 0xc98c59525281a318a1c318818c2)] ?_
  decide +kernel

theorem step107668 : Forces 17 181 16 [1,3,0,15,8,0,12,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135618⟩, True.intro⟩, True.intro⟩, step135619⟩, True.intro⟩, True.intro⟩, step135620⟩, True.intro⟩, True.intro⟩, step135621⟩, step135622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107669 : Forces 17 181 16 [1,3,0,0,8,15,12,14,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x2185062c731464b4a05a4e292612929134618830c2),(555,p 0x1d64c62ca92940b1c318818c2),(556,p 0x759318b14948b1c318818c2)] ?_
  decide +kernel

theorem step135623 : Forces 17 181 17 [1,3,0,0,8,0,12,14,15,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135624 : Forces 17 181 17 [1,3,16,0,8,0,12,14,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160044 : Forces 17 181 18 [1,3,0,16,8,0,12,14,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step160045 : Forces 17 181 18 [1,3,17,16,8,0,12,14,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 2 5 6 9 41 ?_
  decide +kernel

theorem step160046 : Forces 17 181 18 [1,3,0,16,8,17,12,14,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160047 : Forces 17 181 18 [1,3,0,16,8,0,12,14,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step160048 : Forces 17 181 18 [1,3,0,16,8,0,12,14,15,10,9,0,17,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x109cc58d62863124c8314398834518828c2),(1,p 0x19318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step135625 : Forces 17 181 17 [1,3,0,16,8,0,12,14,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160045⟩, True.intro⟩, True.intro⟩, step160046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160047⟩, step160048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135626 : Forces 17 181 17 [1,3,0,0,8,16,12,14,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2185062c7b14318918c41134618830c2),(208,p 0x42c98c58b1c318818c2),(1458,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step135627 : Forces 17 181 17 [1,3,0,0,8,0,12,14,15,10,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step135628 : Forces 17 181 17 [1,3,0,0,8,0,12,14,15,10,9,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step107670 : Forces 17 181 16 [1,3,0,0,8,0,12,14,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135624⟩, step135625⟩, True.intro⟩, step135626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135627⟩, step135628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107671 : Forces 17 181 16 [1,3,0,0,8,0,12,14,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(208,p 0x2141ac1cd58d6a8c96940a49c890628f2c518828c2),(1042,p 0x1ad68a4a468c628b1c318818c2)] ?_
  decide +kernel

theorem step107672 : Forces 17 181 16 [1,3,0,0,8,0,12,14,0,10,9,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87518 : Forces 17 181 15 [1,3,0,0,8,0,12,14,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107667⟩, step107668⟩, True.intro⟩, step107669⟩, True.intro⟩, True.intro⟩, step107670⟩, True.intro⟩, True.intro⟩, step107671⟩, step107672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107673 : Forces 17 181 16 [1,3,0,0,8,0,12,0,14,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step107674 : Forces 17 181 16 [1,3,15,0,8,0,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step135629 : Forces 17 181 17 [1,3,0,15,8,0,12,0,14,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step135630 : Forces 17 181 17 [1,3,16,15,8,0,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135631 : Forces 17 181 17 [1,3,0,15,8,16,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step160049 : Forces 17 181 18 [1,3,0,15,8,0,12,16,14,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step160050 : Forces 17 181 18 [1,3,17,15,8,0,12,16,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 2 5 7 10 40 ?_
  decide +kernel

theorem step160051 : Forces 17 181 18 [1,3,0,15,8,17,12,16,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step160052 : Forces 17 181 18 [1,3,0,15,8,0,12,16,14,10,9,17,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735644831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step160053 : Forces 17 181 18 [1,3,0,15,8,0,12,16,14,10,9,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step135632 : Forces 17 181 17 [1,3,0,15,8,0,12,16,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160050⟩, True.intro⟩, True.intro⟩, step160051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160052⟩, step160053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135633 : Forces 17 181 17 [1,3,0,15,8,0,12,0,14,10,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10a0d6106ac835435a9325a0e54931441883c718838c2),(638,p 0x42835839ab2e520e44831439882c518828c2),(1064,p 0x10840631818c6)] ?_
  decide +kernel

theorem step135634 : Forces 17 181 17 [1,3,0,15,8,0,12,0,14,10,9,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84e62c6b1431892e520e4c8314398834518828c2),(1,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step107675 : Forces 17 181 16 [1,3,0,15,8,0,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135630⟩, True.intro⟩, True.intro⟩, step135631⟩, True.intro⟩, step135632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135633⟩, step135634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135635 : Forces 17 181 17 [1,3,0,0,8,15,12,0,14,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step135636 : Forces 17 181 17 [1,3,16,0,8,15,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135637 : Forces 17 181 17 [1,3,0,16,8,15,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step135638 : Forces 17 181 17 [1,3,0,0,8,15,12,16,14,10,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2185062c7b14318918c41134618830c2),(208,p 0x42c98c58b1c318818c2),(1458,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step135639 : Forces 17 181 17 [1,3,0,0,8,15,12,0,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step135640 : Forces 17 181 17 [1,3,0,0,8,15,12,0,14,10,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step107676 : Forces 17 181 16 [1,3,0,0,8,15,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135636⟩, step135637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135639⟩, step135640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135641 : Forces 17 181 17 [1,3,0,0,8,0,12,15,14,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135642 : Forces 17 181 17 [1,3,16,0,8,0,12,15,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step135643 : Forces 17 181 17 [1,3,0,16,8,0,12,15,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step135644 : Forces 17 181 17 [1,3,0,0,8,16,12,15,14,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step160054 : Forces 17 181 18 [1,3,0,0,8,0,12,15,14,10,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step160055 : Forces 17 181 18 [1,3,17,0,8,0,12,15,14,10,9,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step160056 : Forces 17 181 18 [1,3,0,17,8,0,12,15,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step160057 : Forces 17 181 18 [1,3,0,0,8,17,12,15,14,10,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step160058 : Forces 17 181 18 [1,3,0,0,8,0,12,15,14,10,9,16,17,6,5,2] [] Required := by
  refine collision 7 10 11 14 39 ?_
  decide +kernel

theorem step135645 : Forces 17 181 17 [1,3,0,0,8,0,12,15,14,10,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step160054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160055⟩, step160056⟩, True.intro⟩, step160057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135646 : Forces 17 181 17 [1,3,0,0,8,0,12,15,14,10,9,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step107677 : Forces 17 181 16 [1,3,0,0,8,0,12,15,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135642⟩, step135643⟩, True.intro⟩, step135644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135645⟩, step135646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107678 : Forces 17 181 16 [1,3,0,0,8,0,12,0,14,10,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step107679 : Forces 17 181 16 [1,3,0,0,8,0,12,0,14,10,9,0,15,6,5,2] [] Required := by
  refine priced 9999 [(136,p 0x10a0c58d62863125cb41c992628f34518828c2),(680,p 0x109cc58d62863125ca41c990628f34518828c2),(136,p 0x3263164c841c78c628b1c318818c2),(272,p 0x63184c841c78c628b1c318818c2),(137,p 0x631844841c78c62891c318818c2),(68,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step87519 : Forces 17 181 15 [1,3,0,0,8,0,12,0,14,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107674⟩, step107675⟩, True.intro⟩, step107676⟩, True.intro⟩, step107677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107678⟩, step107679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87520 : Forces 17 181 15 [1,3,0,0,8,0,12,0,0,10,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(164,p 0x42835841ab20d51b64b41ca92629134618830c2),(164,p 0x42835841ab20d51964b41ca92628f34618830c2),(328,p 0x42835841ab1cd51964b41c990628f34618830c2),(410,p 0x1321080c63091c318818c2),(901,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step87521 : Forces 17 181 15 [1,3,0,0,8,0,12,0,0,10,9,0,14,6,5,2] [] Required := by
  refine priced 3 [(1,p 0xd98c5954c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71318 : Forces 17 181 14 [1,3,0,0,8,0,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87515⟩, step87516⟩, True.intro⟩, step87517⟩, True.intro⟩, step87518⟩, step87519⟩, True.intro⟩, True.intro⟩, step87520⟩, step87521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52374 : Forces 17 181 13 [1,3,0,0,8,0,12,0,0,10,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71318
  decide +kernel

theorem step87522 : Forces 17 181 15 [1,3,0,0,8,0,0,12,0,10,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step87523 : Forces 17 181 15 [1,3,14,0,8,0,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a523c63182108)] ?_
  decide +kernel

theorem step87524 : Forces 17 181 15 [1,3,0,14,8,0,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0c590628c989417549314418834618830c2),(1,p 0x430a0c58e628c989417549314418834618830c2),(2,p 0x42e98c58c628b96941344731431882c518828c2)] ?_
  decide +kernel

theorem step87525 : Forces 17 181 15 [1,3,0,0,8,14,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x430a0c58e628c98941728e612729134618830c2),(555,p 0xfb263165494a088e730b1c318818c2),(556,p 0x36631825290e738b1c318818c2)] ?_
  decide +kernel

theorem step107680 : Forces 17 181 16 [1,3,0,0,8,0,14,12,0,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step107681 : Forces 17 181 16 [1,3,15,0,8,0,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step135647 : Forces 17 181 17 [1,3,0,15,8,0,14,12,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step135648 : Forces 17 181 17 [1,3,16,15,8,0,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160059 : Forces 17 181 18 [1,3,0,15,8,16,14,12,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step160060 : Forces 17 181 18 [1,3,17,15,8,16,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a),(4,p 0x430a0c58d628c96940b49c524c),(12,p 0x4309cc58d628c96940a49c4a4c),(8,p 0x216cc62c63145ca4a04a4e),(4,p 0x1b64c62c5252),(2,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step160061 : Forces 17 181 18 [1,3,0,15,8,16,14,12,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step160062 : Forces 17 181 18 [1,3,0,15,8,16,14,12,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step160063 : Forces 17 181 18 [1,3,0,15,8,16,14,12,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step135649 : Forces 17 181 17 [1,3,0,15,8,16,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160061⟩, True.intro⟩, True.intro⟩, step160062⟩, step160063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135650 : Forces 17 181 17 [1,3,0,15,8,0,14,12,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step135651 : Forces 17 181 17 [1,3,0,15,8,0,14,12,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(112,p 0x10a0d6106ac7b5464c4a05a4e54931441883c718838c2),(113,p 0x10a0d6106ac735464c4a05a4e54931441883c618830c2),(674,p 0x8506b0735664b4a0524e44831439882c518828c2),(786,p 0x12948631818c6)] ?_
  decide +kernel

theorem step135652 : Forces 17 181 17 [1,3,0,15,8,0,14,12,0,10,9,0,16,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x84f62c6b1464b4a0524e44831439882c518828c2),(833,p 0xc98c59525281a318a1c318818c2)] ?_
  decide +kernel

theorem step107682 : Forces 17 181 16 [1,3,0,15,8,0,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135648⟩, True.intro⟩, True.intro⟩, step135649⟩, True.intro⟩, True.intro⟩, step135650⟩, True.intro⟩, True.intro⟩, step135651⟩, step135652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135653 : Forces 17 181 17 [1,3,0,0,8,15,14,12,0,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step135654 : Forces 17 181 17 [1,3,16,0,8,15,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160064 : Forces 17 181 18 [1,3,0,16,8,15,14,12,0,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step160065 : Forces 17 181 18 [1,3,17,16,8,15,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 41 ?_
  decide +kernel

theorem step160066 : Forces 17 181 18 [1,3,0,16,8,15,14,12,17,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step160067 : Forces 17 181 18 [1,3,0,16,8,15,14,12,0,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step160068 : Forces 17 181 18 [1,3,0,16,8,15,14,12,0,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step135655 : Forces 17 181 17 [1,3,0,16,8,15,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160066⟩, True.intro⟩, True.intro⟩, step160067⟩, step160068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135656 : Forces 17 181 17 [1,3,0,0,8,15,14,12,16,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step135657 : Forces 17 181 17 [1,3,0,0,8,15,14,12,0,10,9,16,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2)] ?_
  decide +kernel

theorem step135658 : Forces 17 181 17 [1,3,0,0,8,15,14,12,0,10,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step107683 : Forces 17 181 16 [1,3,0,0,8,15,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135654⟩, step135655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135656⟩, True.intro⟩, True.intro⟩, step135657⟩, step135658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135659 : Forces 17 181 17 [1,3,0,0,8,0,14,12,15,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135660 : Forces 17 181 17 [1,3,16,0,8,0,14,12,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160069 : Forces 17 181 18 [1,3,0,16,8,0,14,12,15,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step160070 : Forces 17 181 18 [1,3,17,16,8,0,14,12,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step160071 : Forces 17 181 18 [1,3,0,16,8,17,14,12,15,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step160072 : Forces 17 181 18 [1,3,0,16,8,0,14,12,15,10,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step160073 : Forces 17 181 18 [1,3,0,16,8,0,14,12,15,10,9,0,17,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x109cc58d62863124c8314398834518828c2),(1,p 0x19318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step135661 : Forces 17 181 17 [1,3,0,16,8,0,14,12,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160070⟩, True.intro⟩, True.intro⟩, step160071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160072⟩, step160073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135662 : Forces 17 181 17 [1,3,0,0,8,16,14,12,15,10,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2185062c7b14318918c41134618830c2),(208,p 0x42c98c58b1c318818c2),(1458,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step135663 : Forces 17 181 17 [1,3,0,0,8,0,14,12,15,10,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step135664 : Forces 17 181 17 [1,3,0,0,8,0,14,12,15,10,9,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step107684 : Forces 17 181 16 [1,3,0,0,8,0,14,12,15,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135660⟩, step135661⟩, True.intro⟩, step135662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135663⟩, step135664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107685 : Forces 17 181 16 [1,3,0,0,8,0,14,12,0,10,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(208,p 0x2141ac1cd58d6a8c96940a49c890628f2c518828c2),(1042,p 0x1ad68a4a468c628b1c318818c2)] ?_
  decide +kernel

theorem step107686 : Forces 17 181 16 [1,3,0,0,8,0,14,12,0,10,9,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step87526 : Forces 17 181 15 [1,3,0,0,8,0,14,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107681⟩, step107682⟩, True.intro⟩, step107683⟩, True.intro⟩, True.intro⟩, step107684⟩, True.intro⟩, True.intro⟩, step107685⟩, step107686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87527 : Forces 17 181 15 [1,3,0,0,8,0,0,12,14,10,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(148,p 0x430a0c5906286b1231882ea92629134618830c2),(296,p 0x430a0c58e628631231882ea92629134618830c2),(223,p 0x7d9318b2278c628b1c318818c2),(1111,p 0x759318b2268c628b1c318818c2),(222,p 0x1d318c1e68c628b1c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step87528 : Forces 17 181 15 [1,3,0,0,8,0,0,12,0,10,9,14,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab1ed51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1cd5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step87529 : Forces 17 181 15 [1,3,0,0,8,0,0,12,0,10,9,0,14,6,5,2] [] Required := by
  refine priced 42 [(3,p 0x21418b1ac5192d282e990628f34618830c2),(1,p 0xc98c59525282278c628b1c318818c2),(1,p 0x631829292278c62891c318818c2)] ?_
  decide +kernel

theorem step71319 : Forces 17 181 14 [1,3,0,0,8,0,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87523⟩, step87524⟩, True.intro⟩, step87525⟩, step87526⟩, True.intro⟩, step87527⟩, True.intro⟩, True.intro⟩, step87528⟩, step87529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52375 : Forces 17 181 13 [1,3,0,0,8,0,0,12,0,10,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71319
  decide +kernel

theorem step87530 : Forces 17 181 15 [1,3,0,0,8,0,0,0,12,10,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624caea92628f34618830c2),(4,p 0x861418b1ac50c624baea90628f34618830c2),(12,p 0x861398b1ac50c624baa990628f34518828c2),(8,p 0x42d98c58c628aa688e628b24418820c2),(4,p 0x1b64c62c8a278c62891c318818c2),(2,p 0x1b318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step87531 : Forces 17 181 15 [1,3,14,0,8,0,0,0,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6113c63182108)] ?_
  decide +kernel

theorem step87532 : Forces 17 181 15 [1,3,0,14,8,0,0,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step87533 : Forces 17 181 15 [1,3,0,0,8,14,0,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step107687 : Forces 17 181 16 [1,3,0,0,8,0,14,0,12,10,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step107688 : Forces 17 181 16 [1,3,15,0,8,0,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step135665 : Forces 17 181 17 [1,3,0,15,8,0,14,0,12,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step135666 : Forces 17 181 17 [1,3,16,15,8,0,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160074 : Forces 17 181 18 [1,3,0,15,8,16,14,0,12,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step160075 : Forces 17 181 18 [1,3,17,15,8,16,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x861418b1ac50c624c96838a4184a0a),(137,p 0x861418b1ac50c624b96838a418420a),(409,p 0x861398b1ac50c624b948389418420a),(273,p 0x216cc62c631454941c420c),(136,p 0x6d9318b22420e),(454,p 0x6cc6304210)] ?_
  decide +kernel

theorem step160076 : Forces 17 181 18 [1,3,0,15,8,16,14,17,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step160077 : Forces 17 181 18 [1,3,0,15,8,16,14,0,12,10,9,17,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c9683894184a0a34618830c2),(666,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step160078 : Forces 17 181 18 [1,3,0,15,8,16,14,0,12,10,9,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step135667 : Forces 17 181 17 [1,3,0,15,8,16,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160077⟩, step160078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160079 : Forces 17 181 18 [1,3,0,15,8,0,14,16,12,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step160080 : Forces 17 181 18 [1,3,17,15,8,0,14,16,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x861418b20c50c624631031872e518a24c41061873083982),(46,p 0x861418b20c50c624631031872a498a20c40e61863083182),(2,p 0x430a0c58f628631231882a498a20c40e61863083182),(78,p 0x2185062c6b1431892a418a1cc40c61863083182),(321,p 0x861418b18c50c62499062873103186),(379,p 0x217cc62c63144473143188),(81,p 0x10b66316318a22398a),(308,p 0x859318b1e398a),(14,p 0x1b318c1e318a),(29,p 0x6cc630318c),(978,p 0xc630318c)] ?_
  decide +kernel

theorem step160081 : Forces 17 181 18 [1,3,0,15,8,17,14,16,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 11 31 ?_
  decide +kernel

theorem step160082 : Forces 17 181 18 [1,3,0,15,8,0,14,16,12,10,9,17,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735644831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step160083 : Forces 17 181 18 [1,3,0,15,8,0,14,16,12,10,9,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step135668 : Forces 17 181 17 [1,3,0,15,8,0,14,16,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160080⟩, True.intro⟩, True.intro⟩, step160081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160082⟩, step160083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135669 : Forces 17 181 17 [1,3,0,15,8,0,14,0,12,10,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10a0d6106ac835435a9325a0e54931441883c718838c2),(638,p 0x42835839ab2e520e44831439882c518828c2),(1064,p 0x10840631818c6)] ?_
  decide +kernel

theorem step135670 : Forces 17 181 17 [1,3,0,15,8,0,14,0,12,10,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step107689 : Forces 17 181 16 [1,3,0,15,8,0,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135666⟩, True.intro⟩, True.intro⟩, step135667⟩, True.intro⟩, step135668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135669⟩, step135670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135671 : Forces 17 181 17 [1,3,0,0,8,15,14,0,12,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step135672 : Forces 17 181 17 [1,3,16,0,8,15,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160084 : Forces 17 181 18 [1,3,0,16,8,15,14,0,12,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step160085 : Forces 17 181 18 [1,3,17,16,8,15,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step160086 : Forces 17 181 18 [1,3,0,16,8,15,14,17,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 31 ?_
  decide +kernel

theorem step160087 : Forces 17 181 18 [1,3,0,16,8,15,14,0,12,10,9,17,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c9683894184a0a34618830c2),(666,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step160088 : Forces 17 181 18 [1,3,0,16,8,15,14,0,12,10,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step135673 : Forces 17 181 17 [1,3,0,16,8,15,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160087⟩, step160088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135674 : Forces 17 181 17 [1,3,0,0,8,15,14,16,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2185062c7b14318918c41134618830c2),(208,p 0x42c98c58b1c318818c2),(1458,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step135675 : Forces 17 181 17 [1,3,0,0,8,15,14,0,12,10,9,16,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0d6106ac83543da932620e2d061482913c718838c2),(953,p 0x35ad10840b1c318818c2)] ?_
  decide +kernel

theorem step135676 : Forces 17 181 17 [1,3,0,0,8,15,14,0,12,10,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step107690 : Forces 17 181 16 [1,3,0,0,8,15,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135672⟩, step135673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135675⟩, step135676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135677 : Forces 17 181 17 [1,3,0,0,8,0,14,15,12,10,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step135678 : Forces 17 181 17 [1,3,16,0,8,0,14,15,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step160089 : Forces 17 181 18 [1,3,0,16,8,0,14,15,12,10,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step160090 : Forces 17 181 18 [1,3,17,16,8,0,14,15,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step160091 : Forces 17 181 18 [1,3,0,16,8,17,14,15,12,10,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 11 31 ?_
  decide +kernel

theorem step160092 : Forces 17 181 18 [1,3,0,16,8,0,14,15,12,10,9,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac73544c9314398834618830c2),(1,p 0x39ad1a318a1c318818c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step160093 : Forces 17 181 18 [1,3,0,16,8,0,14,15,12,10,9,0,17,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x109cc58d62863124c8314398834518828c2),(1,p 0x19318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step135679 : Forces 17 181 17 [1,3,0,16,8,0,14,15,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step160089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160090⟩, True.intro⟩, True.intro⟩, step160091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160092⟩, step160093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135680 : Forces 17 181 17 [1,3,0,0,8,16,14,15,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2185062c7b14318918c41134618830c2),(208,p 0x42c98c58b1c318818c2),(1458,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step135681 : Forces 17 181 17 [1,3,0,0,8,0,14,15,12,10,9,16,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d58f6a8a92629134618830c2),(1429,p 0xe6b468c628b1c318818c2)] ?_
  decide +kernel

theorem step135682 : Forces 17 181 17 [1,3,0,0,8,0,14,15,12,10,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step107691 : Forces 17 181 16 [1,3,0,0,8,0,14,15,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135678⟩, step135679⟩, True.intro⟩, step135680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135681⟩, step135682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107692 : Forces 17 181 16 [1,3,0,0,8,0,14,0,12,10,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d58e6a86b5264b41ca92628f34618830c2),(171,p 0x8506b06b565ca41c88e628d2c518828c2),(684,p 0x1ad68942068c628b1c318818c2),(85,p 0x1ad68842068c628b1c318818c2),(256,p 0x63182108)] ?_
  decide +kernel

theorem step107693 : Forces 17 181 16 [1,3,0,0,8,0,14,0,12,10,9,0,15,6,5,2] [] Required := by
  refine priced 9999 [(136,p 0x10a0c58d62863125cb41c992628f34518828c2),(680,p 0x109cc58d62863125ca41c990628f34518828c2),(136,p 0x3263164c841c78c628b1c318818c2),(272,p 0x63184c841c78c628b1c318818c2),(137,p 0x631844841c78c62891c318818c2),(68,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step87534 : Forces 17 181 15 [1,3,0,0,8,0,14,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107688⟩, step107689⟩, True.intro⟩, step107690⟩, True.intro⟩, step107691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107692⟩, step107693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87535 : Forces 17 181 15 [1,3,0,0,8,0,0,14,12,10,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(148,p 0x430a0c5906286b1231882ea92629134618830c2),(296,p 0x430a0c58e628631231882ea92629134618830c2),(223,p 0x7d9318b2278c628b1c318818c2),(1111,p 0x759318b2268c628b1c318818c2),(222,p 0x1d318c1e68c628b1c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step87536 : Forces 17 181 15 [1,3,0,0,8,0,0,0,12,10,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d58e6a8caea92628f34618830c2),(185,p 0x10a0d60d6acbaa88e628d2c518828c2),(185,p 0xd6b499e68c628b1c318818c2),(370,p 0xd6b489e68c628b1c318818c2)] ?_
  decide +kernel

theorem step87537 : Forces 17 181 15 [1,3,0,0,8,0,0,0,12,10,9,0,14,6,5,2] [] Required := by
  refine priced 10000 [(130,p 0x21418b1ec50d624caea94629134618830c2),(649,p 0x21398b1ac50c624baa990628f34518828c2),(390,p 0xc6309a278c628b1c318818c2),(260,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step71320 : Forces 17 181 14 [1,3,0,0,8,0,0,0,12,10,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87531⟩, step87532⟩, True.intro⟩, step87533⟩, step87534⟩, step87535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87536⟩, step87537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52376 : Forces 17 181 13 [1,3,0,0,8,0,0,0,12,10,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71320
  decide +kernel

theorem step52377 : Forces 17 181 13 [1,3,0,0,8,0,0,0,0,10,9,12,0,6,5,2] [] Required := by
  refine priced 10001 [(232,p 0x8506b0835641aa36cb2a9262913c718838c2),(46,p 0x8506b0835641aa36cb2a9262913c618830c2),(232,p 0x8506b0835641aa36caea92629134618830c2),(47,p 0x8506b0835639aa32cae990628f34618830c2),(185,p 0x35ad2a89e68c628b1c318818c2),(488,p 0xd6b49a278c63091c318818c2),(185,p 0x9a278c63091c318818c2),(464,p 0x1344739c2108)] ?_
  decide +kernel

theorem step52378 : Forces 17 181 13 [1,3,0,0,8,0,0,0,0,10,9,0,12,6,5,2] [] Required := by
  refine priced 9998 [(833,p 0x427316358a32baa990628f34518828c2),(278,p 0x19318b2e9a278c628b1c318818c2),(278,p 0x318c2a8a278c62891c318818c2)] ?_
  decide +kernel

theorem step11641 : Forces 17 181 11 [1,3,0,0,8,0,0,0,0,0,9,10,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x10a0d6106aceb2caea92629134618830c2),(351,p 0x10a0d6106acdb2cae990628f34618830c2),(526,p 0x35ad2a9a278c63091c318818c2),(351,p 0x5494a439ce)] ?_
  decide +kernel

theorem step11642 : Forces 17 181 11 [1,3,0,0,8,0,0,0,0,0,9,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x85062d0b2caea92628f34618830c2),(51,p 0x85062cdb2baea90628f34618830c2),(100,p 0x84f62ccb2bae990628f34518828c2),(244,p 0x84e62ccb2baa990628f34518828c2),(99,p 0x84e62ccb2baa990628f2c518828c2),(300,p 0x74c62ccaeaa688e628d24418820c2),(191,p 0x64c62cbaa9a278c628b24318818c2),(4,p 0x64c62cbaa9a278c628b1c318818c2),(4,p 0x64c62cbaa8a278c628b1c318818c2),(144,p 0x64c62cbaa8a278c62891c318818c2),(78,p 0x318c2a9a278c63091c318818c2),(27,p 0x631855344f18c61218c6)] ?_
  decide +kernel

end Pure17L181
