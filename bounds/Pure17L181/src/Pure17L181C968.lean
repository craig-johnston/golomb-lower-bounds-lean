import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88314 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,9,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step88315 : Forces 17 181 15 [1,3,14,0,0,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step109318 : Forces 17 181 16 [1,3,0,14,0,0,8,0,12,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step109319 : Forces 17 181 16 [1,3,15,14,0,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137951 : Forces 17 181 17 [1,3,0,14,15,0,8,0,12,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137952 : Forces 17 181 17 [1,3,16,14,15,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137953 : Forces 17 181 17 [1,3,0,14,15,16,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step137954 : Forces 17 181 17 [1,3,0,14,15,0,8,16,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step161930 : Forces 17 181 18 [1,3,0,14,15,0,8,0,12,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161931 : Forces 17 181 18 [1,3,17,14,15,0,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step173785 : Forces 17 181 19 [1,3,0,14,15,17,8,0,12,9,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173786 : Forces 17 181 19 [1,3,18,14,15,17,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173787 : Forces 17 181 19 [1,3,0,14,15,17,8,18,12,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173788 : Forces 17 181 19 [1,3,0,14,15,17,8,0,12,9,10,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step161932 : Forces 17 181 18 [1,3,0,14,15,17,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161933 : Forces 17 181 18 [1,3,0,14,15,0,8,17,12,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step161934 : Forces 17 181 18 [1,3,0,14,15,0,8,0,12,9,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step137955 : Forces 17 181 17 [1,3,0,14,15,0,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161931⟩, True.intro⟩, True.intro⟩, step161932⟩, True.intro⟩, step161933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137956 : Forces 17 181 17 [1,3,0,14,15,0,8,0,12,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109320 : Forces 17 181 16 [1,3,0,14,15,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137952⟩, True.intro⟩, True.intro⟩, step137953⟩, True.intro⟩, step137954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137955⟩, step137956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137957 : Forces 17 181 17 [1,3,0,14,0,15,8,0,12,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137958 : Forces 17 181 17 [1,3,16,14,0,15,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137959 : Forces 17 181 17 [1,3,0,14,16,15,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step137960 : Forces 17 181 17 [1,3,0,14,0,15,8,16,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(741,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step137961 : Forces 17 181 17 [1,3,0,14,0,15,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine priced 5002 [(115,p 0x10a0d6106ac835439a932620e2d062a41483c718838c2),(115,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(115,p 0x2135ac2a4a0e21061e294824418820c2),(287,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step137962 : Forces 17 181 17 [1,3,0,14,0,15,8,0,12,9,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x85062c83143589325a0e2d062641483c618830c2),(714,p 0xc98c59321071a29481c318818c2),(1072,p 0x32631644841c314a1c318818c2)] ?_
  decide +kernel

theorem step109321 : Forces 17 181 16 [1,3,0,14,0,15,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137958⟩, True.intro⟩, step137959⟩, True.intro⟩, True.intro⟩, step137960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137961⟩, step137962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109322 : Forces 17 181 16 [1,3,0,14,0,0,8,15,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step109323 : Forces 17 181 16 [1,3,0,14,0,0,8,0,12,9,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d60f6ac6b545cb41c9a239482c518828c2),(740,p 0x1ad69121071e294a1c318818c2),(371,p 0x6b5a21081e294a1c318818c2),(1111,p 0x1a294a)] ?_
  decide +kernel

theorem step109324 : Forces 17 181 16 [1,3,0,14,0,0,8,0,12,9,10,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step88316 : Forces 17 181 15 [1,3,0,14,0,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109319⟩, True.intro⟩, step109320⟩, step109321⟩, True.intro⟩, step109322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109323⟩, step109324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109325 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109326 : Forces 17 181 16 [1,3,15,0,14,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137963 : Forces 17 181 17 [1,3,0,15,14,0,8,0,12,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137964 : Forces 17 181 17 [1,3,16,15,14,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161935 : Forces 17 181 18 [1,3,0,15,14,16,8,0,12,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161936 : Forces 17 181 18 [1,3,17,15,14,16,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step161937 : Forces 17 181 18 [1,3,0,15,14,16,8,17,12,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step161938 : Forces 17 181 18 [1,3,0,15,14,16,8,0,12,9,10,17,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1cd499310716830a41442083c718838c2),(769,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step161939 : Forces 17 181 18 [1,3,0,15,14,16,8,0,12,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137965 : Forces 17 181 17 [1,3,0,15,14,16,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161938⟩, step161939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137966 : Forces 17 181 17 [1,3,0,15,14,0,8,16,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step161940 : Forces 17 181 18 [1,3,0,15,14,0,8,0,12,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161941 : Forces 17 181 18 [1,3,17,15,14,0,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step161942 : Forces 17 181 18 [1,3,0,15,14,17,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step161943 : Forces 17 181 18 [1,3,0,15,14,0,8,17,12,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step161944 : Forces 17 181 18 [1,3,0,15,14,0,8,0,12,9,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step137967 : Forces 17 181 17 [1,3,0,15,14,0,8,0,12,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161941⟩, True.intro⟩, True.intro⟩, step161942⟩, True.intro⟩, step161943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137968 : Forces 17 181 17 [1,3,0,15,14,0,8,0,12,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109327 : Forces 17 181 16 [1,3,0,15,14,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137964⟩, True.intro⟩, True.intro⟩, step137965⟩, True.intro⟩, step137966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137967⟩, step137968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109328 : Forces 17 181 16 [1,3,0,0,14,15,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2185062c83143d8932620e2d061482913c718838c2),(468,p 0x85b318b18c515250710830b24418820c2),(117,p 0x2164c62c990838b1c318818c2),(526,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step109329 : Forces 17 181 16 [1,3,0,0,14,0,8,15,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2185062c8314358918c40c61cb9462913c718838c2),(667,p 0x861398b18c50c624990628f2c518828c2),(222,p 0x42d98c58c62888e628b24418820c2),(333,p 0x1b318c0e63091c318818c2)] ?_
  decide +kernel

theorem step109330 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,9,10,15,0,6,5,2] [] Required := by
  refine priced 9998 [(144,p 0x2141ac20d5906a87b5264c41cb9462913c718838c2),(503,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(720,p 0x6b5a21080e63091c318818c2),(1151,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step109331 : Forces 17 181 16 [1,3,0,0,14,0,8,0,12,9,10,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step88317 : Forces 17 181 15 [1,3,0,0,14,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109326⟩, step109327⟩, True.intro⟩, step109328⟩, True.intro⟩, step109329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109330⟩, step109331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88318 : Forces 17 181 15 [1,3,0,0,0,14,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(263,p 0x430a0c5906287b1264c41c5a0c5513c718838c2),(132,p 0x430a0c58e62863125cb41c520c44f34518828c2),(526,p 0x216cc62c631454941c420c3cb24418820c2),(526,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step88319 : Forces 17 181 15 [1,3,0,0,0,0,8,14,12,9,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2185062c6b14318918c41544f2c518828c2),(4,p 0x85b318b18c5113cb24418820c2),(3,p 0xc6306962108)] ?_
  decide +kernel

theorem step88320 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,9,10,14,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2141ac1cd58d6a8b96839344f2c518828c2),(834,p 0x35ad10840f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step88321 : Forces 17 181 15 [1,3,0,0,0,0,8,0,12,9,10,0,14,6,5,2] [] Required := by
  refine priced 9999 [(256,p 0x21418b20c50d624c9683954cf2c518828c2),(513,p 0x6cc62ca92838f34b1c318818c2),(1795,p 0x64c62c890838f3491c318818c2),(257,p 0x318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71418 : Forces 17 181 14 [1,3,0,0,0,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88315⟩, step88316⟩, step88317⟩, step88318⟩, True.intro⟩, step88319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88320⟩, step88321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52727 : Forces 17 181 13 [1,3,0,0,0,0,8,0,12,9,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71418
  decide +kernel

theorem step52728 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,9,10,12,0,6,5,2] [] Required := by
  refine priced 9998 [(55,p 0x8506b0835641aa3ac9883974d13c718838c2),(55,p 0x8506b0835641aa32c9683954513c618830c2),(83,p 0x8506b0835639aa32c96839544f34518828c2),(468,p 0x8506b0835639aa32b94839344f34518828c2),(413,p 0x35ad2a890838f2c91c318818c2),(1708,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step52729 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,9,10,0,12,6,5,2] [] Required := by
  refine priced 10002 [(235,p 0x428316398a32b9683954d134518828c2),(236,p 0x427316358a32b94839344f34518828c2),(235,p 0x427316358a32b94839344f2c518828c2),(470,p 0x19318b2a890838f3491c318818c2),(589,p 0xc630990840d2c91c318818c2),(470,p 0x4c84206962108)] ?_
  decide +kernel

theorem step52730 : Forces 17 181 13 [1,3,0,0,0,0,8,0,0,9,0,10,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step52731 : Forces 17 181 13 [1,3,12,0,0,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step88322 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step88323 : Forces 17 181 15 [1,3,14,12,0,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step88324 : Forces 17 181 15 [1,3,0,12,14,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step109332 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109333 : Forces 17 181 16 [1,3,15,12,0,14,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step109334 : Forces 17 181 16 [1,3,0,12,15,14,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step137969 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step137970 : Forces 17 181 17 [1,3,16,12,0,14,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a525025271e3148),(1666,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step137971 : Forces 17 181 17 [1,3,0,12,16,14,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step137972 : Forces 17 181 17 [1,3,0,12,0,14,8,15,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x2141ac3662d431692239482c518828c2),(666,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step161945 : Forces 17 181 18 [1,3,0,12,0,14,8,15,0,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step173789 : Forces 17 181 19 [1,3,17,12,0,14,8,15,0,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step173790 : Forces 17 181 19 [1,3,17,12,18,14,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 4 6 32 ?_
  decide +kernel

theorem step173791 : Forces 17 181 19 [1,3,17,12,0,14,8,15,18,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 9 33 ?_
  decide +kernel

theorem step173792 : Forces 17 181 19 [1,3,17,12,0,14,8,15,0,9,16,10,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step161946 : Forces 17 181 18 [1,3,17,12,0,14,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173793 : Forces 17 181 19 [1,3,0,12,17,14,8,15,0,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173794 : Forces 17 181 19 [1,3,18,12,17,14,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step173795 : Forces 17 181 19 [1,3,0,12,17,14,8,15,18,9,16,10,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 43 ?_
  decide +kernel

theorem step173796 : Forces 17 181 19 [1,3,0,12,17,14,8,15,0,9,16,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step161947 : Forces 17 181 18 [1,3,0,12,17,14,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161948 : Forces 17 181 18 [1,3,0,12,0,14,8,15,17,9,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161949 : Forces 17 181 18 [1,3,0,12,0,14,8,15,0,9,16,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137973 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161946⟩, True.intro⟩, step161947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137974 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109335 : Forces 17 181 16 [1,3,0,12,0,14,8,15,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step137969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137970⟩, True.intro⟩, step137971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137972⟩, True.intro⟩, step137973⟩, True.intro⟩, step137974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137975 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step137976 : Forces 17 181 17 [1,3,16,12,0,14,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(870,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(434,p 0x2135ac3262d42d692a4a0e21061e2948),(435,p 0x16b588420294a)] ?_
  decide +kernel

theorem step137977 : Forces 17 181 17 [1,3,0,12,16,14,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(370,p 0x4283586cc5a862d254a41c420c2c518828c2)] ?_
  decide +kernel

theorem step137978 : Forces 17 181 17 [1,3,0,12,0,14,8,16,15,9,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step161950 : Forces 17 181 18 [1,3,0,12,0,14,8,0,15,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161951 : Forces 17 181 18 [1,3,17,12,0,14,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac1ad595290710830f1ca40a51852882942)] ?_
  decide +kernel

theorem step161952 : Forces 17 181 18 [1,3,0,12,17,14,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5654a41c420c2c518828c2)] ?_
  decide +kernel

theorem step161953 : Forces 17 181 18 [1,3,0,12,0,14,8,17,15,9,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step161954 : Forces 17 181 18 [1,3,0,12,0,14,8,0,15,9,16,10,17,6,5,2] [] Required := by
  refine collision 8 11 11 16 40 ?_
  decide +kernel

theorem step137979 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161951⟩, True.intro⟩, step161952⟩, True.intro⟩, True.intro⟩, step161953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137980 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109336 : Forces 17 181 16 [1,3,0,12,0,14,8,0,15,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step137975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137976⟩, True.intro⟩, step137977⟩, True.intro⟩, True.intro⟩, step137978⟩, True.intro⟩, True.intro⟩, step137979⟩, True.intro⟩, step137980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137981 : Forces 17 181 17 [1,3,0,12,0,14,8,0,0,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step137982 : Forces 17 181 17 [1,3,16,12,0,14,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x426b5855321071a2948),(2,p 0x4c8420294a)] ?_
  decide +kernel

theorem step137983 : Forces 17 181 17 [1,3,0,12,16,14,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x2141ac1ad59954a41c420c2c518828c2),(1,p 0x4c842018c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step137984 : Forces 17 181 17 [1,3,0,12,0,14,8,16,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step137985 : Forces 17 181 17 [1,3,0,12,0,14,8,0,16,9,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137986 : Forces 17 181 17 [1,3,0,12,0,14,8,0,0,9,15,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109337 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step137981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137982⟩, True.intro⟩, step137983⟩, True.intro⟩, True.intro⟩, step137984⟩, step137985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109338 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step88325 : Forces 17 181 15 [1,3,0,12,0,14,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109333⟩, True.intro⟩, step109334⟩, True.intro⟩, True.intro⟩, step109335⟩, step109336⟩, True.intro⟩, step109337⟩, True.intro⟩, step109338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109339 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step109340 : Forces 17 181 16 [1,3,15,12,0,0,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step109341 : Forces 17 181 16 [1,3,0,12,15,0,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(370,p 0x2141ac3662d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step137987 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step137988 : Forces 17 181 17 [1,3,16,12,0,15,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a525025271e3148),(1666,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step137989 : Forces 17 181 17 [1,3,0,12,16,15,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step137990 : Forces 17 181 17 [1,3,0,12,0,15,8,14,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x2141ac3662d431692239482c518828c2),(666,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step161955 : Forces 17 181 18 [1,3,0,12,0,15,8,14,0,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step173797 : Forces 17 181 19 [1,3,17,12,0,15,8,14,0,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step173798 : Forces 17 181 19 [1,3,17,12,18,15,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 4 6 33 ?_
  decide +kernel

theorem step173799 : Forces 17 181 19 [1,3,17,12,0,15,8,14,18,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 32 ?_
  decide +kernel

theorem step173800 : Forces 17 181 19 [1,3,17,12,0,15,8,14,0,9,16,10,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step161956 : Forces 17 181 18 [1,3,17,12,0,15,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173801 : Forces 17 181 19 [1,3,0,12,17,15,8,14,0,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173802 : Forces 17 181 19 [1,3,18,12,17,15,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step173803 : Forces 17 181 19 [1,3,0,12,17,15,8,14,18,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 32 ?_
  decide +kernel

theorem step173804 : Forces 17 181 19 [1,3,0,12,17,15,8,14,0,9,16,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step161957 : Forces 17 181 18 [1,3,0,12,17,15,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161958 : Forces 17 181 18 [1,3,0,12,0,15,8,14,17,9,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161959 : Forces 17 181 18 [1,3,0,12,0,15,8,14,0,9,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137991 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step161955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161956⟩, True.intro⟩, step161957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137992 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109342 : Forces 17 181 16 [1,3,0,12,0,15,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step137987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137988⟩, True.intro⟩, step137989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137990⟩, True.intro⟩, step137991⟩, True.intro⟩, step137992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109343 : Forces 17 181 16 [1,3,0,12,0,0,8,14,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(805,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(115,p 0x8506b0d98b50b5a489e314824418820c2),(344,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step137993 : Forces 17 181 17 [1,3,0,12,0,0,8,14,0,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step137994 : Forces 17 181 17 [1,3,16,12,0,0,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x426b585494a079a2948),(2,p 0x25291a294a)] ?_
  decide +kernel

theorem step137995 : Forces 17 181 17 [1,3,0,12,16,0,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x8506b0735664b4a0524e4c831439882c518828c2),(527,p 0x8506b06b5664a4a0524e44731439882c518828c2),(526,p 0x12948631818c6)] ?_
  decide +kernel

theorem step137996 : Forces 17 181 17 [1,3,0,12,0,16,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step137997 : Forces 17 181 17 [1,3,0,12,0,0,8,14,16,9,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137998 : Forces 17 181 17 [1,3,0,12,0,0,8,14,0,9,15,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109344 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step137993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137994⟩, True.intro⟩, step137995⟩, step137996⟩, True.intro⟩, True.intro⟩, step137997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109345 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step88326 : Forces 17 181 15 [1,3,0,12,0,0,8,14,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109340⟩, True.intro⟩, step109341⟩, step109342⟩, True.intro⟩, True.intro⟩, step109343⟩, True.intro⟩, step109344⟩, True.intro⟩, step109345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88327 : Forces 17 181 15 [1,3,0,12,0,0,8,0,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac421034529418c6)] ?_
  decide +kernel

theorem step109346 : Forces 17 181 16 [1,3,0,12,0,0,8,0,0,9,14,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step109347 : Forces 17 181 16 [1,3,15,12,0,0,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step109348 : Forces 17 181 16 [1,3,0,12,15,0,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 10005 [(183,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(776,p 0x10a0d60d6accaa520e44731439882c518828c2),(46,p 0x735a55121071e318a24418820c2),(1141,p 0x4c8420318c)] ?_
  decide +kernel

theorem step109349 : Forces 17 181 16 [1,3,0,12,0,15,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109350 : Forces 17 181 16 [1,3,0,12,0,0,8,15,0,9,14,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step109351 : Forces 17 181 16 [1,3,0,12,0,0,8,0,15,9,14,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109352 : Forces 17 181 16 [1,3,0,12,0,0,8,0,0,9,14,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41caa6394834618830c2),(4,p 0x195cb41caa2394834618830c2),(12,p 0x195ca41c9a2394834518828c2),(8,p 0x1754941c89e294824418820c2),(4,p 0x55121071e314a1c318818c2),(2,p 0x1321081a294a1c318818c2)] ?_
  decide +kernel

theorem step88328 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,9,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step109346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109347⟩, True.intro⟩, step109348⟩, step109349⟩, True.intro⟩, step109350⟩, step109351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88329 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,9,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step71419 : Forces 17 181 14 [1,3,0,12,0,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step88322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88323⟩, True.intro⟩, step88324⟩, step88325⟩, True.intro⟩, step88326⟩, step88327⟩, True.intro⟩, step88328⟩, True.intro⟩, step88329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52732 : Forces 17 181 13 [1,3,0,12,0,0,8,0,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71419
  decide +kernel

end Pure17L181
