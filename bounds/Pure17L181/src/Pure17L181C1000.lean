import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step52946 : Forces 17 181 13 [1,3,0,0,0,0,10,8,0,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931281693954cf34618830c2),(4,p 0x10c283166d92d2816939544f34618830c2),(12,p 0x10c273166d92d2814939344f34518828c2),(8,p 0x10b6631665729281293913cb24418820c2),(4,p 0x1b64c62cb94948f3491c318818c2),(2,p 0x6cc630a92948d2c91c318818c2)] ?_
  decide +kernel

theorem step52947 : Forces 17 181 13 [1,3,12,0,0,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a46962108)] ?_
  decide +kernel

theorem step88826 : Forces 17 181 15 [1,3,0,12,0,0,10,8,0,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step88827 : Forces 17 181 15 [1,3,14,12,0,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step88828 : Forces 17 181 15 [1,3,0,12,14,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc5995cb4a0524e4c831439882c518828c2),(1,p 0xc630a92948631818c6)] ?_
  decide +kernel

theorem step110382 : Forces 17 181 16 [1,3,0,12,0,14,10,8,0,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step110383 : Forces 17 181 16 [1,3,15,12,0,14,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step110384 : Forces 17 181 16 [1,3,0,12,15,14,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10c283166d9312816938a4984a4a34618830c2),(445,p 0x861418b36c96940b49c524c34618830c2),(222,p 0x42d98c5995ca4a04a4e24418820c2),(222,p 0x1b318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step110385 : Forces 17 181 16 [1,3,0,12,0,14,10,8,15,0,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(238,p 0x2185062cd98a48c5205a8e294626414834618830c2),(476,p 0x10c2731664c5245a9029472239482c518828c2),(238,p 0x85b318b325a9229481a314824418820c2),(238,p 0x42c98c59729491a294824418820c2),(477,p 0xc6305294)] ?_
  decide +kernel

theorem step110386 : Forces 17 181 16 [1,3,0,12,0,14,10,8,0,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step110387 : Forces 17 181 16 [1,3,0,12,0,14,10,8,0,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step110388 : Forces 17 181 16 [1,3,0,12,0,14,10,8,0,0,9,0,15,6,5,2] [] Required := by
  refine priced 10000 [(357,p 0x10a0c59f64c4a05a4e292626414834618830c2),(1429,p 0x3663165d525281a294824318818c2),(357,p 0x5494a4294a),(357,p 0x4a52)] ?_
  decide +kernel

theorem step88829 : Forces 17 181 15 [1,3,0,12,0,14,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110383⟩, True.intro⟩, step110384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110385⟩, step110386⟩, True.intro⟩, step110387⟩, step110388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88830 : Forces 17 181 15 [1,3,0,12,0,0,10,8,14,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(857,p 0x4309cc599314916a40b51c9a239482c518828c2),(286,p 0x10b663165ca52489a294824418820c2),(571,p 0xc630529434529418c6)] ?_
  decide +kernel

theorem step110389 : Forces 17 181 16 [1,3,0,12,0,0,10,8,0,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step110390 : Forces 17 181 16 [1,3,15,12,0,0,10,8,0,14,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step110391 : Forces 17 181 16 [1,3,0,12,15,0,10,8,0,14,9,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2184e62c63145cb4a0524e4c831439882c518828c2),(1,p 0x318c12948631818c6)] ?_
  decide +kernel

theorem step139379 : Forces 17 181 17 [1,3,0,12,0,15,10,8,0,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step139380 : Forces 17 181 17 [1,3,16,12,0,15,10,8,0,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step139381 : Forces 17 181 17 [1,3,0,12,16,15,10,8,0,14,9,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc58c628b96940a49c4a4c2c518828c2),(1,p 0x18c6094a418c6)] ?_
  decide +kernel

theorem step139382 : Forces 17 181 17 [1,3,0,12,0,15,10,8,16,14,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c58e6286312318826414834618830c2),(833,p 0x10b66316318a1a314824418820c2),(417,p 0xc630294a)] ?_
  decide +kernel

theorem step139383 : Forces 17 181 17 [1,3,0,12,0,15,10,8,0,14,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step139384 : Forces 17 181 17 [1,3,0,12,0,15,10,8,0,14,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(385,p 0x85062c831464c4a05a4e292626414834618830c2),(384,p 0x3a6316318a2e525025271e314824418820c2),(769,p 0xc98c59525281a294824318818c2)] ?_
  decide +kernel

theorem step110392 : Forces 17 181 16 [1,3,0,12,0,15,10,8,0,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139380⟩, True.intro⟩, step139381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139382⟩, True.intro⟩, True.intro⟩, step139383⟩, step139384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110393 : Forces 17 181 16 [1,3,0,12,0,0,10,8,15,14,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step110394 : Forces 17 181 16 [1,3,0,12,0,0,10,8,0,14,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8c96940b49c9a239482c518828c2),(715,p 0x6b5a25291e294a1c318818c2),(1428,p 0x4a5234529418c6),(714,p 0x1a294a)] ?_
  decide +kernel

theorem step110395 : Forces 17 181 16 [1,3,0,12,0,0,10,8,0,14,9,0,15,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x109ec58c628b96940a49c9a239482c518828c2),(1,p 0x3663165494a089a294824418820c2)] ?_
  decide +kernel

theorem step88831 : Forces 17 181 15 [1,3,0,12,0,0,10,8,0,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110390⟩, True.intro⟩, step110391⟩, step110392⟩, True.intro⟩, True.intro⟩, step110393⟩, True.intro⟩, True.intro⟩, step110394⟩, step110395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88832 : Forces 17 181 15 [1,3,0,12,0,0,10,8,0,0,9,14,0,6,5,2] [] Required := by
  refine priced 10000 [(385,p 0x42835841ab36c96940b49c9a239482c518828c2),(384,p 0x42835841ab32b96940a49c9a239482c518828c2),(385,p 0x1ad69725291e294a1c318818c2),(1923,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step88833 : Forces 17 181 15 [1,3,0,12,0,0,10,8,0,0,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x21418b32b96940a49c9a239482c518828c2),(513,p 0x1b318b2ea92940949c89e294824418820c2),(256,p 0x25291a294a)] ?_
  decide +kernel

theorem step71482 : Forces 17 181 14 [1,3,0,12,0,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88827⟩, True.intro⟩, step88828⟩, step88829⟩, True.intro⟩, True.intro⟩, step88830⟩, step88831⟩, True.intro⟩, step88832⟩, step88833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52948 : Forces 17 181 13 [1,3,0,12,0,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71482
  decide +kernel

theorem step52949 : Forces 17 181 13 [1,3,0,0,12,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x861418b3ac98940b49ca92629134618830c2),(392,p 0x861398b32b96940a49c990628f2c518828c2),(392,p 0x3663185d325280c63091c318818c2),(197,p 0xd98c61725290c63091c318818c2),(196,p 0x5294)] ?_
  decide +kernel

theorem step52950 : Forces 17 181 13 [1,3,0,0,0,12,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(513,p 0x861418b3ac98940b49c524c4d134618830c2),(85,p 0x861398b32b96940a49c4a4c44f2c518828c2),(86,p 0x42d98c5995ca4a04a4e3cd24418820c2),(171,p 0x42c98c5975494a04a4e34b24418820c2),(342,p 0x1d64c62cba64a502c91c318818c2),(171,p 0x1b318c2e4a522c91c318818c2),(85,p 0xa5282108)] ?_
  decide +kernel

theorem step52951 : Forces 17 181 13 [1,3,0,0,0,0,10,8,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(15,p 0x861418b366292314816a3954d134518828c2),(261,p 0x861418b326292314816a3954d134518828c2),(14,p 0x861418b326292314816a39344f2c518828c2),(479,p 0x861398b3262922d4816a39344f2c518828c2),(174,p 0x42d98c5992d4914a4133cb24418820c2),(101,p 0x216cc62cb94a4913cb24418820c2),(44,p 0x6d9318b14a50f2c91c318818c2),(297,p 0x1b318c14a50d2c91c318818c2),(44,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step88834 : Forces 17 181 15 [1,3,0,0,0,0,10,8,0,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88835 : Forces 17 181 15 [1,3,14,0,0,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step110396 : Forces 17 181 16 [1,3,0,14,0,0,10,8,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step110397 : Forces 17 181 16 [1,3,15,14,0,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step139385 : Forces 17 181 17 [1,3,0,14,15,0,10,8,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step139386 : Forces 17 181 17 [1,3,16,14,15,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step163030 : Forces 17 181 18 [1,3,0,14,15,16,10,8,0,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step163031 : Forces 17 181 18 [1,3,17,14,15,16,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step163032 : Forces 17 181 18 [1,3,0,14,15,16,10,8,17,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 29 ?_
  decide +kernel

theorem step163033 : Forces 17 181 18 [1,3,0,14,15,16,10,8,0,12,9,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step163034 : Forces 17 181 18 [1,3,0,14,15,16,10,8,0,12,9,0,17,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cc58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step139387 : Forces 17 181 17 [1,3,0,14,15,16,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163032⟩, True.intro⟩, True.intro⟩, step163033⟩, step163034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139388 : Forces 17 181 17 [1,3,0,14,15,0,10,8,16,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(247,p 0x861418b1cc50c6246310549314418834618830c2),(494,p 0x4309cc58c62863124c831439882c518828c2),(247,p 0x216cc62c6314447314318824418820c2),(370,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step139389 : Forces 17 181 17 [1,3,0,14,15,0,10,8,0,12,9,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(769,p 0x1ad6894a4318c1c318818c2),(770,p 0x12948631818c6)] ?_
  decide +kernel

theorem step139390 : Forces 17 181 17 [1,3,0,14,15,0,10,8,0,12,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110398 : Forces 17 181 16 [1,3,0,14,15,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139386⟩, True.intro⟩, True.intro⟩, step139387⟩, True.intro⟩, True.intro⟩, step139388⟩, True.intro⟩, True.intro⟩, step139389⟩, step139390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139391 : Forces 17 181 17 [1,3,0,14,0,15,10,8,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step139392 : Forces 17 181 17 [1,3,16,14,0,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step163035 : Forces 17 181 18 [1,3,0,14,16,15,10,8,0,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step163036 : Forces 17 181 18 [1,3,17,14,16,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step163037 : Forces 17 181 18 [1,3,0,14,16,15,10,8,17,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step163038 : Forces 17 181 18 [1,3,0,14,16,15,10,8,0,12,9,17,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816938a4984a4a34618830c2),(666,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step163039 : Forces 17 181 18 [1,3,0,14,16,15,10,8,0,12,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139393 : Forces 17 181 17 [1,3,0,14,16,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163037⟩, True.intro⟩, True.intro⟩, step163038⟩, step163039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139394 : Forces 17 181 17 [1,3,0,14,0,15,10,8,16,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c58e6286312318826414834618830c2),(833,p 0x10b66316318a1a314824418820c2),(417,p 0xc630294a)] ?_
  decide +kernel

theorem step139395 : Forces 17 181 17 [1,3,0,14,0,15,10,8,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step139396 : Forces 17 181 17 [1,3,0,14,0,15,10,8,0,12,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(385,p 0x85062c831464c4a05a4e292626414834618830c2),(384,p 0x3a6316318a2e525025271e314824418820c2),(769,p 0xc98c59525281a294824318818c2)] ?_
  decide +kernel

theorem step110399 : Forces 17 181 16 [1,3,0,14,0,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139392⟩, True.intro⟩, step139393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139394⟩, True.intro⟩, True.intro⟩, step139395⟩, step139396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110400 : Forces 17 181 16 [1,3,0,14,0,0,10,8,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step110401 : Forces 17 181 16 [1,3,0,14,0,0,10,8,0,12,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(488,p 0x2141ac20d58e6a8c98940b49caa2414834518828c2),(488,p 0x84d6b0b94940949c89e294824418820c2),(731,p 0x6b5a25291a294a1c318818c2),(976,p 0x1a294a)] ?_
  decide +kernel

theorem step110402 : Forces 17 181 16 [1,3,0,14,0,0,10,8,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88836 : Forces 17 181 15 [1,3,0,14,0,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110397⟩, True.intro⟩, step110398⟩, step110399⟩, True.intro⟩, True.intro⟩, step110400⟩, True.intro⟩, True.intro⟩, step110401⟩, step110402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110403 : Forces 17 181 16 [1,3,0,0,14,0,10,8,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step110404 : Forces 17 181 16 [1,3,15,0,14,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step139397 : Forces 17 181 17 [1,3,0,15,14,0,10,8,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step139398 : Forces 17 181 17 [1,3,16,15,14,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step163040 : Forces 17 181 18 [1,3,0,15,14,16,10,8,0,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step163041 : Forces 17 181 18 [1,3,17,15,14,16,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step163042 : Forces 17 181 18 [1,3,0,15,14,16,10,8,17,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 29 ?_
  decide +kernel

theorem step163043 : Forces 17 181 18 [1,3,0,15,14,16,10,8,0,12,9,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step163044 : Forces 17 181 18 [1,3,0,15,14,16,10,8,0,12,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step139399 : Forces 17 181 17 [1,3,0,15,14,16,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163042⟩, True.intro⟩, True.intro⟩, step163043⟩, step163044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139400 : Forces 17 181 17 [1,3,0,15,14,0,10,8,16,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(247,p 0x861418b1cc50c6246310549314418834618830c2),(494,p 0x4309cc58c62863124c831439882c518828c2),(247,p 0x216cc62c6314447314318824418820c2),(370,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step139401 : Forces 17 181 17 [1,3,0,15,14,0,10,8,0,12,9,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(769,p 0x1ad6894a4318c1c318818c2),(770,p 0x12948631818c6)] ?_
  decide +kernel

theorem step139402 : Forces 17 181 17 [1,3,0,15,14,0,10,8,0,12,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110405 : Forces 17 181 16 [1,3,0,15,14,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139398⟩, True.intro⟩, True.intro⟩, step139399⟩, True.intro⟩, True.intro⟩, step139400⟩, True.intro⟩, True.intro⟩, step139401⟩, step139402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139403 : Forces 17 181 17 [1,3,0,0,14,15,10,8,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step139404 : Forces 17 181 17 [1,3,16,0,14,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step163045 : Forces 17 181 18 [1,3,0,16,14,15,10,8,0,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step163046 : Forces 17 181 18 [1,3,17,16,14,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step163047 : Forces 17 181 18 [1,3,0,16,14,15,10,8,17,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 29 ?_
  decide +kernel

theorem step163048 : Forces 17 181 18 [1,3,0,16,14,15,10,8,0,12,9,17,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816938a4984a4a34618830c2),(666,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step163049 : Forces 17 181 18 [1,3,0,16,14,15,10,8,0,12,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139405 : Forces 17 181 17 [1,3,0,16,14,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163047⟩, True.intro⟩, True.intro⟩, step163048⟩, step163049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139406 : Forces 17 181 17 [1,3,0,0,14,15,10,8,16,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(139,p 0x2185062c8314358918c41134618830c2),(278,p 0x2185062c7314318918c41134618830c2),(416,p 0x85b318b18c50d24418820c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step139407 : Forces 17 181 17 [1,3,0,0,14,15,10,8,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step139408 : Forces 17 181 17 [1,3,0,0,14,15,10,8,0,12,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step110406 : Forces 17 181 16 [1,3,0,0,14,15,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139404⟩, step139405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139406⟩, True.intro⟩, True.intro⟩, step139407⟩, step139408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110407 : Forces 17 181 16 [1,3,0,0,14,0,10,8,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2185062c8314358918c40c61cb9462913c718838c2),(667,p 0x861398b18c50c624990628f2c518828c2),(222,p 0x42d98c58c62888e628b24418820c2),(333,p 0x1b318c0e63091c318818c2)] ?_
  decide +kernel

theorem step110408 : Forces 17 181 16 [1,3,0,0,14,0,10,8,0,12,9,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d58e6a8c98940b49ca92629134618830c2),(171,p 0x2141ac20d58e6a8c98940b49c990628f2c518828c2),(427,p 0x6b5a25290c63091c318818c2),(342,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step110409 : Forces 17 181 16 [1,3,0,0,14,0,10,8,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88837 : Forces 17 181 15 [1,3,0,0,14,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110404⟩, step110405⟩, True.intro⟩, step110406⟩, True.intro⟩, True.intro⟩, step110407⟩, True.intro⟩, True.intro⟩, step110408⟩, step110409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88838 : Forces 17 181 15 [1,3,0,0,0,14,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58f628c98940b49c524c4d134618830c2),(476,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(477,p 0x6cc6304a522c91c318818c2),(476,p 0x162108)] ?_
  decide +kernel

theorem step88839 : Forces 17 181 15 [1,3,0,0,0,0,10,8,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2185062c6b14318918c41544f2c518828c2),(4,p 0x85b318b18c5113cb24418820c2),(3,p 0xc6306962108)] ?_
  decide +kernel

theorem step88840 : Forces 17 181 15 [1,3,0,0,0,0,10,8,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d51931281893954d134618830c2),(858,p 0x35ad12948d2c91c318818c2),(571,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step88841 : Forces 17 181 15 [1,3,0,0,0,0,10,8,0,12,9,0,14,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x318c12948d2c91c318818c2),(6667,p 0x18c6094a46962108)] ?_
  decide +kernel

theorem step71483 : Forces 17 181 14 [1,3,0,0,0,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88835⟩, step88836⟩, step88837⟩, step88838⟩, True.intro⟩, True.intro⟩, step88839⟩, True.intro⟩, True.intro⟩, step88840⟩, step88841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52952 : Forces 17 181 13 [1,3,0,0,0,0,10,8,0,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71483
  decide +kernel

theorem step52953 : Forces 17 181 13 [1,3,0,0,0,0,10,8,0,0,9,12,0,6,5,2] [] Required := by
  refine priced 9999 [(127,p 0x8506b0835675931281693954d134618830c2),(63,p 0x8506b08356759312816939344f2c518828c2),(569,p 0x8506b083566592d2814939344f2c518828c2),(507,p 0xd6b4b92948f2c91c318818c2),(1266,p 0x1525291a59218c6),(126,p 0x63182108)] ?_
  decide +kernel

theorem step52954 : Forces 17 181 13 [1,3,0,0,0,0,10,8,0,0,9,0,12,6,5,2] [] Required := by
  refine collision 6 8 12 14 18 ?_
  decide +kernel

theorem step28762 : Forces 17 181 12 [1,3,0,0,0,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52947⟩, step52948⟩, step52949⟩, step52950⟩, True.intro⟩, True.intro⟩, step52951⟩, step52952⟩, True.intro⟩, step52953⟩, step52954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11838 : Forces 17 181 11 [1,3,0,0,0,0,10,8,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28762
  decide +kernel

theorem step11839 : Forces 17 181 11 [1,3,0,0,0,0,0,8,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(109,p 0x10c283166cc52462905d54d134618830c2),(383,p 0x10c283166cc52462905d54cf34618830c2),(218,p 0x10c2731664c5245a9055344d2c518828c2),(164,p 0x10b663165cb52452904d134b24418820c2),(110,p 0x10b263165cb52452904cf34b24418820c2),(54,p 0x6d9318b2e529244f3491c318818c2),(110,p 0x6cc63052943cd2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
