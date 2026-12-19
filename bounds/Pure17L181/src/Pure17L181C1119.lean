import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90770 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,9,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90771 : Forces 17 181 15 [1,3,14,0,0,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step114533 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114534 : Forces 17 181 16 [1,3,15,14,0,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step145325 : Forces 17 181 17 [1,3,0,14,15,0,10,12,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145326 : Forces 17 181 17 [1,3,16,14,15,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step176000 : Forces 17 181 19 [1,3,0,14,15,16,10,12,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step176001 : Forces 17 181 19 [1,3,18,14,15,16,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step177532 : Forces 17 181 20 [1,3,0,14,15,16,10,12,18,9,8,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177533 : Forces 17 181 20 [1,3,19,14,15,16,10,12,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step177534 : Forces 17 181 20 [1,3,0,14,15,16,10,12,18,9,8,19,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step177535 : Forces 17 181 20 [1,3,0,14,15,16,10,12,18,9,8,0,19,6,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step176002 : Forces 17 181 19 [1,3,0,14,15,16,10,12,18,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177534⟩, step177535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176003 : Forces 17 181 19 [1,3,0,14,15,16,10,12,0,9,8,18,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step176004 : Forces 17 181 19 [1,3,0,14,15,16,10,12,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step167803 : Forces 17 181 18 [1,3,0,14,15,16,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step176000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176002⟩, True.intro⟩, True.intro⟩, step176003⟩, step176004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145327 : Forces 17 181 17 [1,3,0,14,15,16,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167803
  decide +kernel

theorem step145328 : Forces 17 181 17 [1,3,0,14,15,0,10,12,16,9,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step145329 : Forces 17 181 17 [1,3,0,14,15,0,10,12,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step145330 : Forces 17 181 17 [1,3,0,14,15,0,10,12,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114535 : Forces 17 181 16 [1,3,0,14,15,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145326⟩, True.intro⟩, True.intro⟩, step145327⟩, True.intro⟩, True.intro⟩, step145328⟩, True.intro⟩, True.intro⟩, step145329⟩, step145330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114536 : Forces 17 181 16 [1,3,0,14,0,15,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x2185062c831464c4a05a4e292626414834618830c2),(612,p 0x10b66316318a2e525025271e294824418820c2),(409,p 0xd98c6094a4294a1c318818c2),(204,p 0x318c12948529418c6)] ?_
  decide +kernel

theorem step114537 : Forces 17 181 16 [1,3,0,14,0,0,10,12,15,9,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c6249a239482c518828c2),(417,p 0x42c98c58c62889a294824418820c2),(417,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114538 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114539 : Forces 17 181 16 [1,3,0,14,0,0,10,12,0,9,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1250,p 0x3263165494a079a29481c318818c2),(833,p 0x3263164c94a079629481c318818c2),(417,p 0x1a294a)] ?_
  decide +kernel

theorem step90772 : Forces 17 181 15 [1,3,0,14,0,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114534⟩, True.intro⟩, step114535⟩, step114536⟩, True.intro⟩, True.intro⟩, step114537⟩, True.intro⟩, True.intro⟩, step114538⟩, step114539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114540 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114541 : Forces 17 181 16 [1,3,15,0,14,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step145331 : Forces 17 181 17 [1,3,0,15,14,0,10,12,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145332 : Forces 17 181 17 [1,3,16,15,14,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step176005 : Forces 17 181 19 [1,3,0,15,14,16,10,12,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step176006 : Forces 17 181 19 [1,3,18,15,14,16,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step176007 : Forces 17 181 19 [1,3,0,15,14,16,10,12,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step176008 : Forces 17 181 19 [1,3,0,15,14,16,10,12,0,9,8,18,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step176009 : Forces 17 181 19 [1,3,0,15,14,16,10,12,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step167804 : Forces 17 181 18 [1,3,0,15,14,16,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step176005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176007⟩, True.intro⟩, True.intro⟩, step176008⟩, step176009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145333 : Forces 17 181 17 [1,3,0,15,14,16,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167804
  decide +kernel

theorem step145334 : Forces 17 181 17 [1,3,0,15,14,0,10,12,16,9,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step145335 : Forces 17 181 17 [1,3,0,15,14,0,10,12,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step145336 : Forces 17 181 17 [1,3,0,15,14,0,10,12,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114542 : Forces 17 181 16 [1,3,0,15,14,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145332⟩, True.intro⟩, True.intro⟩, step145333⟩, True.intro⟩, True.intro⟩, step145334⟩, True.intro⟩, True.intro⟩, step145335⟩, step145336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114543 : Forces 17 181 16 [1,3,0,0,14,15,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x2185062c831464c4a05a4e2d2612929134618830c2),(445,p 0x85b318b18c517292812938b24418820c2),(667,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step114544 : Forces 17 181 16 [1,3,0,0,14,0,10,12,15,9,8,0,0,6,5,2] [] Required := by
  refine priced 5002 [(278,p 0x8613d8b1ac50c624990628f2c518828c2),(833,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114545 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10007 [(541,p 0x2141ac20d5906a8d98940b49ca92629134618830c2),(810,p 0x6b5a25290c63091c318818c2),(1081,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step114546 : Forces 17 181 16 [1,3,0,0,14,0,10,12,0,9,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90773 : Forces 17 181 15 [1,3,0,0,14,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114541⟩, step114542⟩, True.intro⟩, step114543⟩, True.intro⟩, True.intro⟩, step114544⟩, True.intro⟩, True.intro⟩, step114545⟩, step114546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90774 : Forces 17 181 15 [1,3,0,0,0,14,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(445,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(667,p 0x6cc6304a522c91c318818c2),(444,p 0x162108)] ?_
  decide +kernel

theorem step90775 : Forces 17 181 15 [1,3,0,0,0,0,10,12,14,9,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90776 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,9,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step90777 : Forces 17 181 15 [1,3,0,0,0,0,10,12,0,9,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x21418b20c51931281693954512c518828c2),(1482,p 0x64c62ca92940f34b1c318818c2),(741,p 0x318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71725 : Forces 17 181 14 [1,3,0,0,0,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90771⟩, step90772⟩, step90773⟩, step90774⟩, True.intro⟩, True.intro⟩, step90775⟩, True.intro⟩, True.intro⟩, step90776⟩, step90777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53743 : Forces 17 181 13 [1,3,0,0,0,0,10,12,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71725
  decide +kernel

theorem step53744 : Forces 17 181 13 [1,3,0,0,0,0,10,0,12,9,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x861418b20c50e624c9883975513c718838c2),(702,p 0x42d98c58c628a92838f3cb24418820c2),(175,p 0x1b318c10840d2c91c318818c2),(351,p 0x162108)] ?_
  decide +kernel

theorem step53745 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,9,8,12,0,6,5,2] [] Required := by
  refine priced 10002 [(235,p 0x8506b083563daa32c96839544f34618830c2),(236,p 0x8506b0835635aa32b96839544f34618830c2),(235,p 0x8506b0835635aa32b96839344f2c518828c2),(353,p 0xd6b4990840d2c91c318818c2),(1176,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53746 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,9,8,0,12,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x428316418a32c9683954cf34618830c2),(51,p 0x428316358a32b96839544f34618830c2),(100,p 0x427b16318a32b96839344f34518828c2),(244,p 0x427316318a32b94839344f34518828c2),(99,p 0x427316318a32b94839344f2c518828c2),(300,p 0x3a6316318a2ea9283913cd24418820c2),(191,p 0x19318b2a990838f34b24318818c2),(4,p 0x19318b2a990838f34b1c318818c2),(4,p 0x19318b2a890838f34b1c318818c2),(144,p 0x19318b2a890838f3491c318818c2),(78,p 0xc630990840d2c91c318818c2),(27,p 0x18c61321081a59218c6)] ?_
  decide +kernel

theorem step53747 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,9,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a3262505d54cf34618830c2),(4,p 0x10c28316358a325a505d544f34618830c2),(12,p 0x10c27316358a325a5055344f34518828c2),(8,p 0x10b66316318a2e52504d13cb24418820c2),(4,p 0x1b64c62c525244f3491c318818c2),(2,p 0x6cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step53748 : Forces 17 181 13 [1,3,12,0,0,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291e6962108)] ?_
  decide +kernel

theorem step53749 : Forces 17 181 13 [1,3,0,12,0,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x861418b1cc51931282eaa2414834618830c2),(555,p 0x859318b18c51729282289a294824418820c2),(556,p 0x739c294a)] ?_
  decide +kernel

theorem step90778 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,9,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step90779 : Forces 17 181 15 [1,3,14,0,12,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step114547 : Forces 17 181 16 [1,3,0,14,12,0,0,10,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c989417549314398834618830c2),(4,p 0x430a0c58d628c969417548314398834618830c2),(12,p 0x4309cc58d628c9694154c8314398834518828c2),(8,p 0x216cc62c63145ca4a09a2398a24418820c2),(4,p 0x36c98c58a4a489e318a1c318818c2),(2,p 0x36631825291e318c1c318818c2)] ?_
  decide +kernel

theorem step114548 : Forces 17 181 16 [1,3,15,14,12,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062c831464c4a0cae518a24c41061873083982),(46,p 0x2185062c831464c4a0caa498a20c40e61863083182),(2,p 0x2185062c7b1464c4a0baa498a20c40e61863083182),(78,p 0x2185062c6b1464b4a0baa418a1cc40c61863083182),(321,p 0x861418b18c5192d282a99062873103186),(379,p 0x42f98c58c628b9494134473143188),(81,p 0x216cc62c63145ca4a09a2398a),(308,p 0x10b263165ca4a089e398a),(14,p 0xd98c6094a489e318a),(29,p 0x36631825291e318c),(754,p 0x631825291e318c),(224,p 0x318c1e318c)] ?_
  decide +kernel

theorem step145337 : Forces 17 181 17 [1,3,0,14,12,15,0,10,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step145338 : Forces 17 181 17 [1,3,16,14,12,15,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step145339 : Forces 17 181 17 [1,3,0,14,12,15,16,10,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step145340 : Forces 17 181 17 [1,3,0,14,12,15,0,10,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step145341 : Forces 17 181 17 [1,3,0,14,12,15,0,10,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x10a0d6106ac7b5464c4a0b92730839441c834618830c2),(2000,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step145342 : Forces 17 181 17 [1,3,0,14,12,15,0,10,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114549 : Forces 17 181 16 [1,3,0,14,12,15,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145339⟩, True.intro⟩, step145340⟩, True.intro⟩, True.intro⟩, step145341⟩, step145342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145343 : Forces 17 181 17 [1,3,0,14,12,0,15,10,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145344 : Forces 17 181 17 [1,3,16,14,12,0,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step176010 : Forces 17 181 19 [1,3,0,14,12,16,15,10,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step176011 : Forces 17 181 19 [1,3,18,14,12,16,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step176012 : Forces 17 181 19 [1,3,0,14,12,16,15,10,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step176013 : Forces 17 181 19 [1,3,0,14,12,16,15,10,0,9,8,18,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step176014 : Forces 17 181 19 [1,3,0,14,12,16,15,10,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 16 31 ?_
  decide +kernel

theorem step167805 : Forces 17 181 18 [1,3,0,14,12,16,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step176010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176012⟩, True.intro⟩, True.intro⟩, step176013⟩, step176014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145345 : Forces 17 181 17 [1,3,0,14,12,16,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167805
  decide +kernel

theorem step145346 : Forces 17 181 17 [1,3,0,14,12,0,15,10,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145347 : Forces 17 181 17 [1,3,0,14,12,0,15,10,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step145348 : Forces 17 181 17 [1,3,0,14,12,0,15,10,0,9,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(196,p 0x85062c731464b4a05a4e4c8314418834618830c2),(294,p 0x85062c6b1464b4a05a4e4c8314398834518828c2),(98,p 0x84e62c63145cb4a0524e44831431882c518828c2),(1275,p 0xc98c59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step114550 : Forces 17 181 16 [1,3,0,14,12,0,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145344⟩, True.intro⟩, True.intro⟩, step145345⟩, True.intro⟩, True.intro⟩, step145346⟩, True.intro⟩, True.intro⟩, step145347⟩, step145348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114551 : Forces 17 181 16 [1,3,0,14,12,0,0,10,15,9,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2185062c7314318918c417549314418834618830c2),(555,p 0x42c98c58c62889e318a24418820c2)] ?_
  decide +kernel

theorem step114552 : Forces 17 181 16 [1,3,0,14,12,0,0,10,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10005 [(522,p 0x2141ac20d58e6a8c9894174c8314418834618830c2),(174,p 0x2141ac20d58e6a8c9894174c831439882c518828c2),(261,p 0x6b5a25291e318c1c318818c2),(1391,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step114553 : Forces 17 181 16 [1,3,0,14,12,0,0,10,0,9,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90780 : Forces 17 181 15 [1,3,0,14,12,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114548⟩, True.intro⟩, True.intro⟩, step114549⟩, step114550⟩, True.intro⟩, step114551⟩, True.intro⟩, True.intro⟩, step114552⟩, step114553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114554 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step114555 : Forces 17 181 16 [1,3,15,0,12,14,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step145349 : Forces 17 181 17 [1,3,0,15,12,14,0,10,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step145350 : Forces 17 181 17 [1,3,16,15,12,14,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step145351 : Forces 17 181 17 [1,3,0,15,12,14,16,10,0,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145352 : Forces 17 181 17 [1,3,0,15,12,14,0,10,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step145353 : Forces 17 181 17 [1,3,0,15,12,14,0,10,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x10a0d6106ac7b5464c4a0b92730839441c834618830c2),(2000,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step145354 : Forces 17 181 17 [1,3,0,15,12,14,0,10,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114556 : Forces 17 181 16 [1,3,0,15,12,14,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145351⟩, True.intro⟩, step145352⟩, True.intro⟩, True.intro⟩, step145353⟩, step145354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145355 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step145356 : Forces 17 181 17 [1,3,16,0,12,14,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step176015 : Forces 17 181 19 [1,3,0,16,12,14,15,10,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step176016 : Forces 17 181 19 [1,3,18,16,12,14,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step176017 : Forces 17 181 19 [1,3,0,16,12,14,15,10,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step176018 : Forces 17 181 19 [1,3,0,16,12,14,15,10,0,9,8,18,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step176019 : Forces 17 181 19 [1,3,0,16,12,14,15,10,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 15 29 ?_
  decide +kernel

theorem step167806 : Forces 17 181 18 [1,3,0,16,12,14,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step176015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176017⟩, True.intro⟩, True.intro⟩, step176018⟩, step176019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145357 : Forces 17 181 17 [1,3,0,16,12,14,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167806
  decide +kernel

theorem step145358 : Forces 17 181 17 [1,3,0,0,12,14,15,10,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145359 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,9,8,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(1,p 0x1294891c318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step145360 : Forces 17 181 17 [1,3,0,0,12,14,15,10,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step114557 : Forces 17 181 16 [1,3,0,0,12,14,15,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145356⟩, step145357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145358⟩, True.intro⟩, True.intro⟩, step145359⟩, step145360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114558 : Forces 17 181 16 [1,3,0,0,12,14,0,10,15,9,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(159,p 0x2185062c8314358918c41728e612729134618830c2),(317,p 0x2185062c7314318918c41728e612729134618830c2),(476,p 0x85b318b18c51320e60e728d24418820c2),(477,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step114559 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(222,p 0x2141ac20d5906a8c98941728e612729134618830c2),(445,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(666,p 0x6b5a25290e73891c318818c2),(445,p 0x739c2108)] ?_
  decide +kernel

theorem step114560 : Forces 17 181 16 [1,3,0,0,12,14,0,10,0,9,8,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90781 : Forces 17 181 15 [1,3,0,0,12,14,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114555⟩, step114556⟩, True.intro⟩, True.intro⟩, step114557⟩, True.intro⟩, step114558⟩, True.intro⟩, True.intro⟩, step114559⟩, step114560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114561 : Forces 17 181 16 [1,3,0,0,12,0,14,10,0,9,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114562 : Forces 17 181 16 [1,3,15,0,12,0,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step145361 : Forces 17 181 17 [1,3,0,15,12,0,14,10,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step145362 : Forces 17 181 17 [1,3,16,15,12,0,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step176020 : Forces 17 181 19 [1,3,0,15,12,16,14,10,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step176021 : Forces 17 181 19 [1,3,18,15,12,16,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step176022 : Forces 17 181 19 [1,3,0,15,12,16,14,10,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step176023 : Forces 17 181 19 [1,3,0,15,12,16,14,10,0,9,8,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step176024 : Forces 17 181 19 [1,3,0,15,12,16,14,10,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step167807 : Forces 17 181 18 [1,3,0,15,12,16,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step176020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176022⟩, True.intro⟩, True.intro⟩, step176023⟩, step176024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145363 : Forces 17 181 17 [1,3,0,15,12,16,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167807
  decide +kernel

theorem step176025 : Forces 17 181 19 [1,3,0,15,12,0,14,10,16,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step176026 : Forces 17 181 19 [1,3,18,15,12,0,14,10,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step177536 : Forces 17 181 20 [1,3,0,15,12,18,14,10,16,9,8,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177537 : Forces 17 181 20 [1,3,19,15,12,18,14,10,16,9,8,0,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 49 ?_
  decide +kernel

theorem step177538 : Forces 17 181 20 [1,3,0,15,12,18,14,10,16,9,8,19,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step177539 : Forces 17 181 20 [1,3,0,15,12,18,14,10,16,9,8,0,19,6,5,2] [] Required := by
  refine collision 5 7 12 16 32 ?_
  decide +kernel

theorem step176027 : Forces 17 181 19 [1,3,0,15,12,18,14,10,16,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177538⟩, step177539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176028 : Forces 17 181 19 [1,3,0,15,12,0,14,10,16,9,8,18,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step176029 : Forces 17 181 19 [1,3,0,15,12,0,14,10,16,9,8,0,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step167808 : Forces 17 181 18 [1,3,0,15,12,0,14,10,16,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step176025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176026⟩, True.intro⟩, True.intro⟩, step176027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176028⟩, step176029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145364 : Forces 17 181 17 [1,3,0,15,12,0,14,10,16,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167808
  decide +kernel

theorem step145365 : Forces 17 181 17 [1,3,0,15,12,0,14,10,0,9,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145366 : Forces 17 181 17 [1,3,0,15,12,0,14,10,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114563 : Forces 17 181 16 [1,3,0,15,12,0,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145362⟩, True.intro⟩, True.intro⟩, step145363⟩, True.intro⟩, True.intro⟩, step145364⟩, True.intro⟩, True.intro⟩, step145365⟩, step145366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145367 : Forces 17 181 17 [1,3,0,0,12,15,14,10,0,9,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step145368 : Forces 17 181 17 [1,3,16,0,12,15,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step176030 : Forces 17 181 19 [1,3,0,16,12,15,14,10,0,9,8,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step176031 : Forces 17 181 19 [1,3,18,16,12,15,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step176032 : Forces 17 181 19 [1,3,0,16,12,15,14,10,18,9,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step176033 : Forces 17 181 19 [1,3,0,16,12,15,14,10,0,9,8,18,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c34618830c2),(1,p 0xd6b44a521c318818c2),(6,p 0x94a418c6)] ?_
  decide +kernel

theorem step176034 : Forces 17 181 19 [1,3,0,16,12,15,14,10,0,9,8,0,18,6,5,2] [] Required := by
  refine collision 5 7 12 15 29 ?_
  decide +kernel

theorem step167809 : Forces 17 181 18 [1,3,0,16,12,15,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step176030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176032⟩, True.intro⟩, True.intro⟩, step176033⟩, step176034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145369 : Forces 17 181 17 [1,3,0,16,12,15,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step167809
  decide +kernel

theorem step145370 : Forces 17 181 17 [1,3,0,0,12,15,14,10,16,9,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(185,p 0x2185062c8314318918c41134618830c2),(93,p 0x42c98c58b1c318818c2),(833,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step145371 : Forces 17 181 17 [1,3,0,0,12,15,14,10,0,9,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145372 : Forces 17 181 17 [1,3,0,0,12,15,14,10,0,9,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step114564 : Forces 17 181 16 [1,3,0,0,12,15,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step145367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145368⟩, step145369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145370⟩, True.intro⟩, True.intro⟩, step145371⟩, step145372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114565 : Forces 17 181 16 [1,3,0,0,12,0,14,10,15,9,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114566 : Forces 17 181 16 [1,3,0,0,12,0,14,10,0,9,8,15,0,6,5,2] [] Required := by
  refine priced 10007 [(541,p 0x2141ac20d5906a8d98940b49ca92629134618830c2),(810,p 0x6b5a25290c63091c318818c2),(1081,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step114567 : Forces 17 181 16 [1,3,0,0,12,0,14,10,0,9,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90782 : Forces 17 181 15 [1,3,0,0,12,0,14,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114562⟩, step114563⟩, True.intro⟩, step114564⟩, True.intro⟩, True.intro⟩, step114565⟩, True.intro⟩, True.intro⟩, step114566⟩, step114567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90783 : Forces 17 181 15 [1,3,0,0,12,0,0,10,14,9,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(345,p 0x430a0c5906286b1231882ea92629134618830c2),(172,p 0x859318b2278c628b24318818c2),(1724,p 0x759318b2268c628b1c318818c2),(862,p 0x3c63182108),(345,p 0x739c2108)] ?_
  decide +kernel

theorem step90784 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,9,8,14,0,6,5,2] [] Required := by
  refine priced 10007 [(136,p 0x42835841ab20d51b312832a92629134618830c2),(216,p 0x42835841ab1cd51931282ea92629134618830c2),(82,p 0x42835841ab1cd51931282e990629134618830c2),(216,p 0x42835841ab1ad51931282e990628f34618830c2),(55,p 0x42835841ab1ad51931282e990628f2c518828c2),(569,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step90785 : Forces 17 181 15 [1,3,0,0,12,0,0,10,0,9,8,0,14,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x21418b1cc5192d282e990628f34518828c2),(344,p 0x18c6094a478c63091c318818c2),(2069,p 0x12948f18c61218c6)] ?_
  decide +kernel

theorem step71726 : Forces 17 181 14 [1,3,0,0,12,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90779⟩, step90780⟩, True.intro⟩, step90781⟩, step90782⟩, True.intro⟩, step90783⟩, True.intro⟩, True.intro⟩, step90784⟩, step90785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53750 : Forces 17 181 13 [1,3,0,0,12,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71726
  decide +kernel

theorem step53751 : Forces 17 181 13 [1,3,0,0,0,12,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x861418b20c51931282e51cc4d134618830c2),(445,p 0x85b318b18c5172d282641cc3cd24418820c2),(667,p 0xd98c6094a439ce2c91c318818c2),(444,p 0x1ce7162108)] ?_
  decide +kernel

theorem step53752 : Forces 17 181 13 [1,3,0,0,0,0,12,10,0,9,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x861418b20c51931281693954d134618830c2),(612,p 0x85b318b18c51729281293913cb24418820c2),(409,p 0x1b318c12948d2c91c318818c2),(204,p 0x631825291a59218c6),(204,p 0x6962108),(408,p 0x162108),(204,p 0x294a)] ?_
  decide +kernel

theorem step53753 : Forces 17 181 13 [1,3,0,0,0,0,0,10,12,9,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(55,p 0x861418b1cc50c62463105d54cf34618830c2),(438,p 0x861418b1ac50c62463105d54cf34618830c2),(55,p 0x861418b1ac50c62463105d344d34518828c2),(438,p 0x216cc62c63144d13cb24418820c2),(110,p 0x216cc62c631444f34b24418820c2),(82,p 0x3663183cd2c91c318818c2)] ?_
  decide +kernel

theorem step53754 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,9,8,12,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x8506b0835641aa3262505d545134618830c2),(555,p 0xd6b44a5244d2c91c318818c2),(556,p 0xd6b44a523cd2c91c318818c2),(1111,p 0x1e6962108)] ?_
  decide +kernel

theorem step53755 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,9,8,0,12,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x428316418a3262505d54cf34618830c2),(51,p 0x428316358a325a505d544f34618830c2),(100,p 0x427b16318a325a505d344f34518828c2),(244,p 0x427316318a325a5055344f34518828c2),(99,p 0x427316318a325a5055344f2c518828c2),(300,p 0x3a6316318a2e52504d13cd24418820c2),(191,p 0x19318b2a4a5044f34b24318818c2),(4,p 0x19318b2a4a5044f34b1c318818c2),(4,p 0x64c62c525244f34b1c318818c2),(144,p 0x64c62c525244f3491c318818c2),(78,p 0xc6304a523cd2c91c318818c2),(27,p 0x18c6094a479a59218c6)] ?_
  decide +kernel

theorem step28851 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53748⟩, step53749⟩, step53750⟩, step53751⟩, step53752⟩, True.intro⟩, step53753⟩, True.intro⟩, True.intro⟩, step53754⟩, step53755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12059 : Forces 17 181 11 [1,3,0,0,0,0,0,10,0,9,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28851
  decide +kernel

theorem step12060 : Forces 17 181 11 [1,3,0,0,0,0,0,0,10,9,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2279a59218c6)] ?_
  decide +kernel

theorem step12061 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,9,8,10,0,6,5,2] [] Required := by
  refine priced 9996 [(563,p 0x10a0d6106ac835465965545134618830c2),(282,p 0x6b5a5513cd2c91c318818c2),(704,p 0x6b5a4d13cd2c91c318818c2),(282,p 0x9a279a59218c6),(282,p 0x2689e6962108),(281,p 0x12948739c2108),(282,p 0x739c2108)] ?_
  decide +kernel

theorem step12062 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,9,8,0,10,6,5,2] [] Required := by
  refine priced 10000 [(2,p 0x85062c831465965755344718838c2),(46,p 0x85062c83146596554d13c618830c2),(2,p 0x85062c7b146595d54d13c618830c2),(78,p 0x85062c6b146575d544f34618830c2),(321,p 0x85062c631465755344f34518828c2),(379,p 0x7cc62c63145d54d13cd2c418820c2),(81,p 0x6cc62c63145d54d13cb24418820c2),(308,p 0x3263165d544f3cb1c318818c2),(14,p 0x63184d144f3491c318818c2),(43,p 0x63184d13cd2c91c318818c2),(740,p 0xc6309a279a59218c6),(224,p 0x631844f18c61218c6)] ?_
  decide +kernel

theorem step4045 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,0,8,9,0,6,5,2] [] Required := by
  refine priced 10002 [(108,p 0x2141ac20d5a175965544f34618830c2),(108,p 0x2141ac20d59b6595d344f34518828c2),(433,p 0x2141ac20d59965755344f34518828c2),(108,p 0x2141ac20d59965755344f2c518828c2),(162,p 0x1ad6974d144f2c91c318818c2),(54,p 0x174d144f2c91c318818c2),(162,p 0x154d13cd2c91c318818c2),(1189,p 0x2a9a279a59218c6)] ?_
  decide +kernel

theorem step4046 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,0,8,0,9,6,5,2] [] Required := by
  refine priced 10002 [(456,p 0x10a0c59b6575d544f34618830c2),(110,p 0x10a0c59b6575d344f34518828c2),(91,p 0x109cc59b5d755144f2c518828c2),(18,p 0xe9ac5995d74d13cd2c518828c2),(256,p 0xe9ac5975d54d13cb24418820c2),(73,p 0xc98c5975d344f34b1c318818c2),(73,p 0x18c6175d344f34b1c318818c2),(54,p 0x18c61755344f3491c318818c2),(19,p 0x18c61755144f3491c318818c2),(54,p 0x18c6174d144d3491c318818c2),(92,p 0x2e9a279a59218c6)] ?_
  decide +kernel

theorem step4047 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,0,0,8,0,6,5,2] [9] Required := by
  refine priced 282 [(4,p 0x42835885b6595d54cf34618830c2),(4,p 0x42835885b6575d544f34618830c2),(12,p 0x42835875b65755344f34518828c2),(8,p 0x426b586595d54d13cb24418820c2),(4,p 0x6b5a65755144f3491c318818c2),(2,p 0x6b5a5d54d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step4048 : Forces 17 181 10 [1,3,9,0,0,0,0,0,0,0,0,8,0,6,5,2] [] Required := by
  refine collision 0 3 13 16 13 ?_
  decide +kernel

theorem step4049 : Forces 17 181 10 [1,3,0,9,0,0,0,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac42db2baa9a2394834618830c2),(2,p 0x2141ac3acb2baa9a239482c518828c2),(3,p 0x5d54d13c631818c6)] ?_
  decide +kernel

theorem step4050 : Forces 17 181 10 [1,3,0,0,9,0,0,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac42db2baa990628f34618830c2),(2,p 0x2141ac3acb2baa990628f2c518828c2),(3,p 0x5d54d13c631818c6)] ?_
  decide +kernel

theorem step12063 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,0,0,8,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db2cae51cc4cf34618830c2),(4,p 0x2141ac42db2bae51cc44f34618830c2),(12,p 0x2141ac3adb2baa49cc44f34518828c2),(8,p 0x2135ac32caeaa641cc3cb24418820c2),(4,p 0x35ad32baa8a239cc3491c318818c2),(2,p 0xd6b4baa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step12064 : Forces 17 181 11 [1,3,10,0,0,9,0,0,0,0,0,8,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step12065 : Forces 17 181 11 [1,3,0,10,0,9,0,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(316,p 0x10a0d6216d965528e622414834618830c2),(316,p 0x10a0d6216d95d528e622394834618830c2),(52,p 0x10a0d61d6595d528e622394834618830c2),(158,p 0x10a0d61965755320e61e314824418820c2),(842,p 0x1755344739c18c6),(369,p 0x5494a439ce)] ?_
  decide +kernel

theorem step12066 : Forces 17 181 11 [1,3,0,0,10,9,0,0,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10003 [(185,p 0x10a0d6216d965728e612728f34618830c2),(556,p 0x10a0d6216d95d528e612728f34618830c2),(185,p 0xd6b4caeaa288e73091c318818c2),(185,p 0x35ad2eaa688e73891c318818c2),(185,p 0x5494a439ce)] ?_
  decide +kernel

end Pure17L181
