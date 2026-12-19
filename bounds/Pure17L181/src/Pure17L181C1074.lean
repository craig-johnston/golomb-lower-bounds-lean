import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53441 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,8,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a3262505d54cf34618830c2),(4,p 0x10c28316358a325a505d544f34618830c2),(12,p 0x10c27316358a325a5055344f34518828c2),(8,p 0x10b66316318a2e52504d13cb24418820c2),(4,p 0x1b64c62c525244f3491c318818c2),(2,p 0x6cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step53442 : Forces 17 181 13 [1,3,12,0,0,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291e6962108)] ?_
  decide +kernel

theorem step53443 : Forces 17 181 13 [1,3,0,12,0,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861418b1cc51931282eaa2414834618830c2),(64,p 0x85d318b18c5172d282689e31482c518828c2),(449,p 0x85b318b18c51729282689a314824418820c2),(192,p 0xd98c6094a489a294a1c318818c2),(320,p 0x739c294a)] ?_
  decide +kernel

theorem step90010 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,8,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step90011 : Forces 17 181 15 [1,3,14,0,12,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step112930 : Forces 17 181 16 [1,3,0,14,12,0,0,10,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c989417549314398834618830c2),(4,p 0x430a0c58d628c969417548314398834618830c2),(12,p 0x4309cc58d628c9694154c8314398834518828c2),(8,p 0x216cc62c63145ca4a09a2398a24418820c2),(4,p 0x36c98c58a4a489e318a1c318818c2),(2,p 0x36631825291e318c1c318818c2)] ?_
  decide +kernel

theorem step112931 : Forces 17 181 16 [1,3,15,14,12,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831464c4a0cae518a24c41061873083982),(46,p 0x2185062c831464c4a0caa498a20c40e61863083182),(2,p 0x2185062c7b1464c4a0baa498a20c40e61863083182),(78,p 0x2185062c6b1464b4a0baa418a1cc40c61863083182),(321,p 0x861418b18c5192d282a99062873103186),(379,p 0x42f98c58c628b9494134473143188),(81,p 0x216cc62c63145ca4a09a2398a),(308,p 0x10b263165ca4a089e398a),(14,p 0xd98c6094a489e318a),(29,p 0x36631825291e318c),(754,p 0x631825291e318c),(224,p 0x318c1e318c)] ?_
  decide +kernel

theorem step142919 : Forces 17 181 17 [1,3,0,14,12,15,0,10,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step142920 : Forces 17 181 17 [1,3,16,14,12,15,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step142921 : Forces 17 181 17 [1,3,0,14,12,15,16,10,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step142922 : Forces 17 181 17 [1,3,0,14,12,15,0,10,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step142923 : Forces 17 181 17 [1,3,0,14,12,15,0,10,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step142924 : Forces 17 181 17 [1,3,0,14,12,15,0,10,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112932 : Forces 17 181 16 [1,3,0,14,12,15,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142921⟩, True.intro⟩, step142922⟩, True.intro⟩, True.intro⟩, step142923⟩, step142924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142925 : Forces 17 181 17 [1,3,0,14,12,0,15,10,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142926 : Forces 17 181 17 [1,3,16,14,12,0,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175277 : Forces 17 181 19 [1,3,0,14,12,16,15,10,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175278 : Forces 17 181 19 [1,3,18,14,12,16,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175279 : Forces 17 181 19 [1,3,0,14,12,16,15,10,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step175280 : Forces 17 181 19 [1,3,0,14,12,16,15,10,0,8,9,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step175281 : Forces 17 181 19 [1,3,0,14,12,16,15,10,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 16 31 ?_
  decide +kernel

theorem step165820 : Forces 17 181 18 [1,3,0,14,12,16,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175279⟩, True.intro⟩, True.intro⟩, step175280⟩, step175281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142927 : Forces 17 181 17 [1,3,0,14,12,16,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165820
  decide +kernel

theorem step142928 : Forces 17 181 17 [1,3,0,14,12,0,15,10,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step142929 : Forces 17 181 17 [1,3,0,14,12,0,15,10,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step142930 : Forces 17 181 17 [1,3,0,14,12,0,15,10,0,8,9,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e4c831439882c518828c2),(1250,p 0xc98c59525281e318a1c318818c2),(833,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step112933 : Forces 17 181 16 [1,3,0,14,12,0,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142926⟩, True.intro⟩, True.intro⟩, step142927⟩, True.intro⟩, True.intro⟩, step142928⟩, True.intro⟩, True.intro⟩, step142929⟩, step142930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112934 : Forces 17 181 16 [1,3,0,14,12,0,0,10,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2185062c7314318918c417549314418834618830c2),(555,p 0x42c98c58c62889e318a24418820c2)] ?_
  decide +kernel

theorem step112935 : Forces 17 181 16 [1,3,0,14,12,0,0,10,0,8,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8c989417548314418834618830c2),(171,p 0x10a0d60d6acc96941544731431882c518828c2),(256,p 0x6b5a25291e318c1c318818c2),(1539,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step112936 : Forces 17 181 16 [1,3,0,14,12,0,0,10,0,8,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90012 : Forces 17 181 15 [1,3,0,14,12,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112931⟩, True.intro⟩, True.intro⟩, step112932⟩, step112933⟩, True.intro⟩, step112934⟩, True.intro⟩, True.intro⟩, step112935⟩, step112936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112937 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step112938 : Forces 17 181 16 [1,3,15,0,12,14,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step142931 : Forces 17 181 17 [1,3,0,15,12,14,0,10,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step142932 : Forces 17 181 17 [1,3,16,15,12,14,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step142933 : Forces 17 181 17 [1,3,0,15,12,14,16,10,0,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step142934 : Forces 17 181 17 [1,3,0,15,12,14,0,10,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step142935 : Forces 17 181 17 [1,3,0,15,12,14,0,10,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step142936 : Forces 17 181 17 [1,3,0,15,12,14,0,10,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112939 : Forces 17 181 16 [1,3,0,15,12,14,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142933⟩, True.intro⟩, step142934⟩, True.intro⟩, True.intro⟩, step142935⟩, step142936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142937 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142938 : Forces 17 181 17 [1,3,16,0,12,14,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step175282 : Forces 17 181 19 [1,3,0,16,12,14,15,10,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175283 : Forces 17 181 19 [1,3,18,16,12,14,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175284 : Forces 17 181 19 [1,3,0,16,12,14,15,10,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step175285 : Forces 17 181 19 [1,3,0,16,12,14,15,10,0,8,9,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step175286 : Forces 17 181 19 [1,3,0,16,12,14,15,10,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 15 29 ?_
  decide +kernel

theorem step165821 : Forces 17 181 18 [1,3,0,16,12,14,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175284⟩, True.intro⟩, True.intro⟩, step175285⟩, step175286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142939 : Forces 17 181 17 [1,3,0,16,12,14,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165821
  decide +kernel

theorem step142940 : Forces 17 181 17 [1,3,0,0,12,14,15,10,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step142941 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,8,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step142942 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step112940 : Forces 17 181 16 [1,3,0,0,12,14,15,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142938⟩, step142939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142940⟩, True.intro⟩, True.intro⟩, step142941⟩, step142942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112941 : Forces 17 181 16 [1,3,0,0,12,14,0,10,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 10005 [(508,p 0x2185062c7b14318918c41728e612729134618830c2),(304,p 0x85b318b18c51320e60e728d2c418820c2),(102,p 0x2164c62c88e730b24318818c2),(457,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step112942 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,8,9,15,0,6,5,2] [] Required := by
  refine priced 10002 [(227,p 0x2141ac20d5906a8c98941728e612729134618830c2),(455,p 0x2141ac20d58e6a8c98941728e610729134618830c2),(454,p 0x25290e73891c318818c2),(455,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step112943 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,8,9,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90013 : Forces 17 181 15 [1,3,0,0,12,14,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112938⟩, step112939⟩, True.intro⟩, True.intro⟩, step112940⟩, True.intro⟩, step112941⟩, True.intro⟩, True.intro⟩, step112942⟩, step112943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112944 : Forces 17 181 16 [1,3,0,0,12,0,14,10,0,8,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112945 : Forces 17 181 16 [1,3,15,0,12,0,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step142943 : Forces 17 181 17 [1,3,0,15,12,0,14,10,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142944 : Forces 17 181 17 [1,3,16,15,12,0,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step175287 : Forces 17 181 19 [1,3,0,15,12,16,14,10,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175288 : Forces 17 181 19 [1,3,18,15,12,16,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175289 : Forces 17 181 19 [1,3,0,15,12,16,14,10,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step175290 : Forces 17 181 19 [1,3,0,15,12,16,14,10,0,8,9,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step175291 : Forces 17 181 19 [1,3,0,15,12,16,14,10,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step165822 : Forces 17 181 18 [1,3,0,15,12,16,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175289⟩, True.intro⟩, True.intro⟩, step175290⟩, step175291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142945 : Forces 17 181 17 [1,3,0,15,12,16,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165822
  decide +kernel

theorem step142946 : Forces 17 181 17 [1,3,0,15,12,0,14,10,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142947 : Forces 17 181 17 [1,3,0,15,12,0,14,10,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0d6106ac835464c4a05a4e548314418834618830c2),(208,p 0x10a0d6106ac735464b4a05a4e4c831439882c518828c2),(417,p 0x1ad6894a4318c1c318818c2),(1875,p 0x12948631818c6)] ?_
  decide +kernel

theorem step142948 : Forces 17 181 17 [1,3,0,15,12,0,14,10,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step112946 : Forces 17 181 16 [1,3,0,15,12,0,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142944⟩, True.intro⟩, True.intro⟩, step142945⟩, True.intro⟩, True.intro⟩, step142946⟩, True.intro⟩, True.intro⟩, step142947⟩, step142948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142949 : Forces 17 181 17 [1,3,0,0,12,15,14,10,0,8,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142950 : Forces 17 181 17 [1,3,16,0,12,15,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step175292 : Forces 17 181 19 [1,3,0,16,12,15,14,10,0,8,9,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step175293 : Forces 17 181 19 [1,3,18,16,12,15,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step175294 : Forces 17 181 19 [1,3,0,16,12,15,14,10,18,8,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step175295 : Forces 17 181 19 [1,3,0,16,12,15,14,10,0,8,9,18,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step175296 : Forces 17 181 19 [1,3,0,16,12,15,14,10,0,8,9,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 15 29 ?_
  decide +kernel

theorem step165823 : Forces 17 181 18 [1,3,0,16,12,15,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step175292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175294⟩, True.intro⟩, True.intro⟩, step175295⟩, step175296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142951 : Forces 17 181 17 [1,3,0,16,12,15,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step165823
  decide +kernel

theorem step142952 : Forces 17 181 17 [1,3,0,0,12,15,14,10,16,8,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142953 : Forces 17 181 17 [1,3,0,0,12,15,14,10,0,8,9,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(1,p 0x1294891c318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step142954 : Forces 17 181 17 [1,3,0,0,12,15,14,10,0,8,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step112947 : Forces 17 181 16 [1,3,0,0,12,15,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142950⟩, step142951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142952⟩, True.intro⟩, True.intro⟩, step142953⟩, step142954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112948 : Forces 17 181 16 [1,3,0,0,12,0,14,10,15,8,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step112949 : Forces 17 181 16 [1,3,0,0,12,0,14,10,0,8,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step112950 : Forces 17 181 16 [1,3,0,0,12,0,14,10,0,8,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90014 : Forces 17 181 15 [1,3,0,0,12,0,14,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112945⟩, step112946⟩, True.intro⟩, step112947⟩, True.intro⟩, True.intro⟩, step112948⟩, True.intro⟩, True.intro⟩, step112949⟩, step112950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90015 : Forces 17 181 15 [1,3,0,0,12,0,0,10,14,8,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(78,p 0x430a0c5906286b1231882ea92629134618830c2),(387,p 0x430a0c58e628631231882ea92629134618830c2),(233,p 0x859318b2278c628b24318818c2),(1162,p 0x759318b2268c628b1c318818c2),(466,p 0x739c2108)] ?_
  decide +kernel

theorem step90016 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,8,9,14,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab20d51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step90017 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,8,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x21418b20c51931282ea92629134618830c2),(371,p 0x21358b18c5172d282a890628d2c518828c2),(555,p 0x18c61525282278c628b1c318818c2),(185,p 0x18c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step71630 : Forces 17 181 14 [1,3,0,0,12,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90011⟩, step90012⟩, True.intro⟩, step90013⟩, step90014⟩, True.intro⟩, step90015⟩, True.intro⟩, True.intro⟩, step90016⟩, step90017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53444 : Forces 17 181 13 [1,3,0,0,12,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71630
  decide +kernel

theorem step53445 : Forces 17 181 13 [1,3,0,0,0,12,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x861418b20c51931282e51cc4d134618830c2),(445,p 0x85b318b18c5172d282641cc3cd24418820c2),(667,p 0xd98c6094a439ce2c91c318818c2),(444,p 0x1ce7162108)] ?_
  decide +kernel

theorem step53446 : Forces 17 181 13 [1,3,0,0,0,0,12,10,0,8,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x861418b20c51931281693954d134618830c2),(612,p 0x85b318b18c51729281293913cb24418820c2),(409,p 0x1b318c12948d2c91c318818c2),(204,p 0x631825291a59218c6),(204,p 0x6962108),(408,p 0x162108),(204,p 0x294a)] ?_
  decide +kernel

theorem step53447 : Forces 17 181 13 [1,3,0,0,0,0,0,10,12,8,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(511,p 0x861418b1ac50c62463105d54cf34618830c2),(85,p 0x4309cc58d62863125513cd2c518828c2),(425,p 0x216cc62c63144d13cb24418820c2),(43,p 0x10b2631644d34b24318818c2),(127,p 0x3663183cd2c91c318818c2)] ?_
  decide +kernel

theorem step53448 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,8,9,12,0,6,5,2] [] Required := by
  refine priced 10005 [(412,p 0x8506b0835641aa3262505d545134618830c2),(207,p 0x8506b0835639aa3262505d344f2c518828c2),(206,p 0xd6b44a5244d2c91c318818c2),(309,p 0xd6b44a523cd2c91c318818c2),(1650,p 0x94a479a59218c6)] ?_
  decide +kernel

theorem step53449 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,8,9,0,12,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x428316418a3662505d54d134618830c2),(1429,p 0xc6304a523cd2c91c318818c2),(1428,p 0x25291e6962108)] ?_
  decide +kernel

theorem step28817 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53442⟩, step53443⟩, step53444⟩, step53445⟩, step53446⟩, True.intro⟩, step53447⟩, True.intro⟩, True.intro⟩, step53448⟩, step53449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11979 : Forces 17 181 11 [1,3,0,0,0,0,0,10,0,8,9,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28817
  decide +kernel

theorem step11980 : Forces 17 181 11 [1,3,0,0,0,0,0,0,10,8,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2279a59218c6)] ?_
  decide +kernel

theorem step11981 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,8,9,10,0,6,5,2] [] Required := by
  refine priced 9996 [(563,p 0x10a0d6106ac835465965545134618830c2),(282,p 0x6b5a5513cd2c91c318818c2),(704,p 0x6b5a4d13cd2c91c318818c2),(282,p 0x9a279a59218c6),(282,p 0x2689e6962108),(281,p 0x12948739c2108),(282,p 0x739c2108)] ?_
  decide +kernel

theorem step11982 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,8,9,0,10,6,5,2] [] Required := by
  refine priced 10000 [(2,p 0x85062c831465965755344718838c2),(46,p 0x85062c83146596554d13c618830c2),(2,p 0x85062c7b146595d54d13c618830c2),(78,p 0x85062c6b146575d544f34618830c2),(321,p 0x85062c631465755344f34518828c2),(379,p 0x7cc62c63145d54d13cd2c418820c2),(81,p 0x6cc62c63145d54d13cb24418820c2),(308,p 0x3263165d544f3cb1c318818c2),(14,p 0x63184d144f3491c318818c2),(43,p 0x63184d13cd2c91c318818c2),(740,p 0xc6309a279a59218c6),(224,p 0x631844f18c61218c6)] ?_
  decide +kernel

theorem step11983 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,8,0,9,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46595d54cf34618830c2),(4,p 0x2141ac426ad46575d544f34618830c2),(12,p 0x2141ac3a6ad465755344f34518828c2),(8,p 0x2135ac3262d45d54d13cb24418820c2),(4,p 0x35ad325ad455144f3491c318818c2),(2,p 0xd6b45ad64d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step11984 : Forces 17 181 11 [1,3,10,0,0,0,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11985 : Forces 17 181 11 [1,3,0,10,0,0,0,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(260,p 0x10a0d621396a32caeaa2414834618830c2),(389,p 0x10a0d61b316a32aaa89e39482c518828c2),(260,p 0x10a0d619316a2eaa689e31482c418820c2),(130,p 0x109cd619316a2eaa289a314824418820c2),(779,p 0x16b59344f34529418c6),(520,p 0x2d6b2689e318c),(130,p 0xb5ac89e318c)] ?_
  decide +kernel

end Pure17L181
