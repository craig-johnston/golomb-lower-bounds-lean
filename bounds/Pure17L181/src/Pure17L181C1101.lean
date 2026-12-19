import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53621 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931281693954cf34618830c2),(4,p 0x10c283166d92d2816939544f34618830c2),(12,p 0x10c273166d92d2814939344f34518828c2),(8,p 0x10b6631665729281293913cb24418820c2),(4,p 0x1b64c62cb94948f3491c318818c2),(2,p 0x6cc630a92948d2c91c318818c2)] ?_
  decide +kernel

theorem step53622 : Forces 17 181 13 [1,3,12,0,0,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a46962108)] ?_
  decide +kernel

theorem step90458 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step90459 : Forces 17 181 15 [1,3,14,12,0,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61525291a294a)] ?_
  decide +kernel

theorem step90460 : Forces 17 181 15 [1,3,0,12,14,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc5995cb4a0524e4c831439882c518828c2),(1,p 0xc630a92948631818c6)] ?_
  decide +kernel

theorem step113868 : Forces 17 181 16 [1,3,0,12,0,14,9,10,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step113869 : Forces 17 181 16 [1,3,15,12,0,14,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step113870 : Forces 17 181 16 [1,3,0,12,15,14,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10c283166d9312816938a4984a4a34618830c2),(445,p 0x861418b36c96940b49c524c34618830c2),(222,p 0x42d98c5995ca4a04a4e24418820c2),(222,p 0x1b318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step113871 : Forces 17 181 16 [1,3,0,12,0,14,9,10,15,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(74,p 0x2185062cd98a48c5205a8e294626414834618830c2),(741,p 0x10c2731664c5245a902d472239482c518828c2),(74,p 0x10c2731664b5245a9029472239482c518828c2),(148,p 0x42c98c59729491a294824418820c2),(296,p 0x36c98c58b528294a1c318818c2)] ?_
  decide +kernel

theorem step113872 : Forces 17 181 16 [1,3,0,12,0,14,9,10,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step113873 : Forces 17 181 16 [1,3,0,12,0,14,9,10,0,0,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113874 : Forces 17 181 16 [1,3,0,12,0,14,9,10,0,0,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x109ec5995cb4a0524e25262239482c518828c2),(834,p 0x3263165ca4a4314a1c318818c2)] ?_
  decide +kernel

theorem step90461 : Forces 17 181 15 [1,3,0,12,0,14,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113869⟩, True.intro⟩, step113870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113871⟩, step113872⟩, True.intro⟩, step113873⟩, step113874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90462 : Forces 17 181 15 [1,3,0,12,0,0,9,10,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(77,p 0x430a0c599314916a40b51c9a2394834518828c2),(846,p 0x4309cc599314916a40b51c9a239482c518828c2),(154,p 0x10b263165ca52489a294824418820c2),(77,p 0x3263162d4a1e294a1c318818c2),(154,p 0x6318294a1a294a1c318818c2)] ?_
  decide +kernel

theorem step113875 : Forces 17 181 16 [1,3,0,12,0,0,9,10,0,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step113876 : Forces 17 181 16 [1,3,15,12,0,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144359 : Forces 17 181 17 [1,3,0,12,15,0,9,10,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144360 : Forces 17 181 17 [1,3,16,12,15,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step167079 : Forces 17 181 18 [1,3,0,12,15,16,9,10,0,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167080 : Forces 17 181 18 [1,3,17,12,15,16,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167081 : Forces 17 181 18 [1,3,0,12,15,16,9,10,17,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 31 ?_
  decide +kernel

theorem step167082 : Forces 17 181 18 [1,3,0,12,15,16,9,10,0,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167083 : Forces 17 181 18 [1,3,0,12,15,16,9,10,0,14,8,0,17,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cc58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step144361 : Forces 17 181 17 [1,3,0,12,15,16,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167081⟩, True.intro⟩, True.intro⟩, step167082⟩, step167083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144362 : Forces 17 181 17 [1,3,0,12,15,0,9,10,16,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144363 : Forces 17 181 17 [1,3,0,12,15,0,9,10,0,14,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d6106ac6b5464b4a05a4e4c8314418834518828c2),(370,p 0x1ad6894a4318c1c318818c2),(1482,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144364 : Forces 17 181 17 [1,3,0,12,15,0,9,10,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step113877 : Forces 17 181 16 [1,3,0,12,15,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144360⟩, True.intro⟩, True.intro⟩, step144361⟩, True.intro⟩, True.intro⟩, step144362⟩, True.intro⟩, True.intro⟩, step144363⟩, step144364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144365 : Forces 17 181 17 [1,3,0,12,0,15,9,10,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144366 : Forces 17 181 17 [1,3,16,12,0,15,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step167084 : Forces 17 181 18 [1,3,0,12,16,15,9,10,0,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167085 : Forces 17 181 18 [1,3,17,12,16,15,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167086 : Forces 17 181 18 [1,3,0,12,16,15,9,10,17,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 31 ?_
  decide +kernel

theorem step175743 : Forces 17 181 19 [1,3,0,12,16,15,9,10,0,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175744 : Forces 17 181 19 [1,3,18,12,16,15,9,10,0,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175745 : Forces 17 181 19 [1,3,0,12,16,15,9,10,18,14,8,17,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 40 ?_
  decide +kernel

theorem step175746 : Forces 17 181 19 [1,3,0,12,16,15,9,10,0,14,8,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step167087 : Forces 17 181 18 [1,3,0,12,16,15,9,10,0,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167088 : Forces 17 181 18 [1,3,0,12,16,15,9,10,0,14,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144367 : Forces 17 181 17 [1,3,0,12,16,15,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167086⟩, True.intro⟩, True.intro⟩, step167087⟩, step167088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144368 : Forces 17 181 17 [1,3,0,12,0,15,9,10,16,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x2184f62c631431892239482c518828c2),(953,p 0x10b66316318a1e294824418820c2),(952,p 0xc630294a)] ?_
  decide +kernel

theorem step144369 : Forces 17 181 17 [1,3,0,12,0,15,9,10,0,14,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144370 : Forces 17 181 17 [1,3,0,12,0,15,9,10,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113878 : Forces 17 181 16 [1,3,0,12,0,15,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144366⟩, True.intro⟩, step144367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144368⟩, True.intro⟩, True.intro⟩, step144369⟩, step144370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113879 : Forces 17 181 16 [1,3,0,12,0,0,9,10,15,14,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x861398b18c50c6249a239482c518828c2),(666,p 0x42d98c58c62889e294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step113880 : Forces 17 181 16 [1,3,0,12,0,0,9,10,0,14,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step113881 : Forces 17 181 16 [1,3,0,12,0,0,9,10,0,14,8,0,15,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0c58e628c96940b49c9a2394834518828c2),(1,p 0x3263165494a079a294824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step90463 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113876⟩, True.intro⟩, step113877⟩, step113878⟩, True.intro⟩, True.intro⟩, step113879⟩, True.intro⟩, True.intro⟩, step113880⟩, step113881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90464 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x42835841ab32c96940a49c9a239482c518828c2),(1,p 0x1ad69725291e294a1c318818c2),(4,p 0x2a4a5234529418c6),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step90465 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 9998 [(833,p 0x21418b32b96940a49c9a2394834518828c2),(278,p 0x1b318b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step71686 : Forces 17 181 14 [1,3,0,12,0,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90459⟩, True.intro⟩, step90460⟩, step90461⟩, True.intro⟩, True.intro⟩, step90462⟩, step90463⟩, True.intro⟩, step90464⟩, step90465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53623 : Forces 17 181 13 [1,3,0,12,0,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71686
  decide +kernel

theorem step90466 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step90467 : Forces 17 181 15 [1,3,14,0,12,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a9294863182108)] ?_
  decide +kernel

theorem step90468 : Forces 17 181 15 [1,3,0,14,12,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x4309cc5995cb4a0524e4c831439882c518828c2),(1,p 0xc630a92948631818c6)] ?_
  decide +kernel

theorem step90469 : Forces 17 181 15 [1,3,0,0,12,14,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(217,p 0x430a0c59b64c4a05a4e292612929134618830c2),(218,p 0x430a0c59b64b4a05a4e292612929134518828c2),(217,p 0x2184e62ccae5a50292712930f2c518828c2),(1087,p 0x759318b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step90470 : Forces 17 181 15 [1,3,0,0,12,0,9,10,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40b51c990628f2c518828c2),(834,p 0x3ac98c58b52878c628b1c318818c2)] ?_
  decide +kernel

theorem step113882 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step113883 : Forces 17 181 16 [1,3,15,0,12,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144371 : Forces 17 181 17 [1,3,0,15,12,0,9,10,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144372 : Forces 17 181 17 [1,3,16,15,12,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step167089 : Forces 17 181 18 [1,3,0,15,12,16,9,10,0,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167090 : Forces 17 181 18 [1,3,17,15,12,16,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step167091 : Forces 17 181 18 [1,3,0,15,12,16,9,10,17,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step167092 : Forces 17 181 18 [1,3,0,15,12,16,9,10,0,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167093 : Forces 17 181 18 [1,3,0,15,12,16,9,10,0,14,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144373 : Forces 17 181 17 [1,3,0,15,12,16,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167091⟩, True.intro⟩, True.intro⟩, step167092⟩, step167093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144374 : Forces 17 181 17 [1,3,0,15,12,0,9,10,16,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144375 : Forces 17 181 17 [1,3,0,15,12,0,9,10,0,14,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d6106ac6b5464b4a05a4e4c8314418834518828c2),(370,p 0x1ad6894a4318c1c318818c2),(1482,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144376 : Forces 17 181 17 [1,3,0,15,12,0,9,10,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step113884 : Forces 17 181 16 [1,3,0,15,12,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144372⟩, True.intro⟩, True.intro⟩, step144373⟩, True.intro⟩, True.intro⟩, step144374⟩, True.intro⟩, True.intro⟩, step144375⟩, step144376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113885 : Forces 17 181 16 [1,3,0,0,12,15,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x2185062c731464b4a05a4e292612929134618830c2),(555,p 0x1d64c62ca92940b1c318818c2),(556,p 0x1d64c62c992940b1c318818c2)] ?_
  decide +kernel

theorem step113886 : Forces 17 181 16 [1,3,0,0,12,0,9,10,15,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step113887 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,14,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x2141ac20d58e6a8c98940b49c992629134618830c2),(357,p 0x2141ac20d58d6a8c96940b49c990628f2c518828c2),(357,p 0x6b5a4c94a078c628b1c318818c2),(358,p 0x25290c63091c318818c2),(357,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step113888 : Forces 17 181 16 [1,3,0,0,12,0,9,10,0,14,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90471 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113883⟩, step113884⟩, True.intro⟩, step113885⟩, True.intro⟩, True.intro⟩, step113886⟩, True.intro⟩, True.intro⟩, step113887⟩, step113888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90472 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 10006 [(227,p 0x42835841ab3ac98940b49c992629134618830c2),(228,p 0x42835841ab36c98940b49c992629134618830c2),(303,p 0x42835841ab32c96940b49c990628f2c518828c2),(151,p 0x6b5a5ca4a478c62891c318818c2),(76,p 0x1ad69725290c63091c318818c2),(303,p 0x1725290c63091c318818c2),(76,p 0x1525290c63091c318818c2)] ?_
  decide +kernel

theorem step90473 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x21418b32b96940b49c990628f2c518828c2),(740,p 0xc98c5975494a078c628b1c318818c2),(371,p 0x18c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step71687 : Forces 17 181 14 [1,3,0,0,12,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90467⟩, step90468⟩, True.intro⟩, step90469⟩, True.intro⟩, True.intro⟩, step90470⟩, step90471⟩, True.intro⟩, step90472⟩, step90473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53624 : Forces 17 181 13 [1,3,0,0,12,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71687
  decide +kernel

theorem step90474 : Forces 17 181 15 [1,3,0,0,0,12,9,10,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49c524c4cf34618830c2),(4,p 0x861418b36c96940b49c524c44f34618830c2),(12,p 0x861398b36c96940a49c4a4c44f34518828c2),(8,p 0x42d98c5995ca4a04a4e3cb24418820c2),(4,p 0x6d9318b2e52523491c318818c2),(2,p 0x1b318c2a4a522c91c318818c2)] ?_
  decide +kernel

theorem step90475 : Forces 17 181 15 [1,3,14,0,0,12,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6152529162108)] ?_
  decide +kernel

theorem step113889 : Forces 17 181 16 [1,3,0,14,0,12,9,10,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step113890 : Forces 17 181 16 [1,3,15,14,0,12,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step113891 : Forces 17 181 16 [1,3,0,14,15,12,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10c283166d9312816938a4984a4a34618830c2),(445,p 0x861418b36c96940b49c524c34618830c2),(222,p 0x42d98c5995ca4a04a4e24418820c2),(222,p 0x1b318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step113892 : Forces 17 181 16 [1,3,0,14,0,12,9,10,15,0,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(491,p 0x2185062cd98a48c5205a8e294626414834618830c2),(70,p 0x2185062cd98a48b5205a8e29462239482c518828c2),(281,p 0x85b318b325a9229481e294824418820c2),(105,p 0x42d98c59729491e294824418820c2),(386,p 0x3ac98c58b528294a1c318818c2)] ?_
  decide +kernel

theorem step144377 : Forces 17 181 17 [1,3,0,14,0,12,9,10,0,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144378 : Forces 17 181 17 [1,3,16,14,0,12,9,10,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step144379 : Forces 17 181 17 [1,3,0,14,16,12,9,10,0,15,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x861418b1ac519312816938a4984a4a34618830c2),(445,p 0x430a0c58d628c96940b49c524c34618830c2),(222,p 0x216cc62c63145ca4a04a4e24418820c2),(222,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step144380 : Forces 17 181 17 [1,3,0,14,0,12,9,10,16,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 10 31 ?_
  decide +kernel

theorem step144381 : Forces 17 181 17 [1,3,0,14,0,12,9,10,0,15,8,16,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x10a0d6106ac835464c4a05a4e2d2626414834618830c2),(1111,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step144382 : Forces 17 181 17 [1,3,0,14,0,12,9,10,0,15,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step113893 : Forces 17 181 16 [1,3,0,14,0,12,9,10,0,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144378⟩, True.intro⟩, step144379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144380⟩, True.intro⟩, True.intro⟩, step144381⟩, step144382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113894 : Forces 17 181 16 [1,3,0,14,0,12,9,10,0,0,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(500,p 0x2141ac20d59d64c4a05a4e292626414834618830c2),(167,p 0x2141ac20d59b64b4a0524e25262239482c518828c2),(500,p 0x6b5a5c94a4294a1c318818c2),(333,p 0x6b5a5494a4294a1c318818c2)] ?_
  decide +kernel

theorem step113895 : Forces 17 181 16 [1,3,0,14,0,12,9,10,0,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90476 : Forces 17 181 15 [1,3,0,14,0,12,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113890⟩, True.intro⟩, step113891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113892⟩, step113893⟩, True.intro⟩, step113894⟩, step113895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90477 : Forces 17 181 15 [1,3,0,0,14,12,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(217,p 0x430a0c59b64c4a05a4e292612929134618830c2),(218,p 0x430a0c59b64b4a05a4e292612929134518828c2),(217,p 0x2184e62ccae5a50292712930f2c518828c2),(1087,p 0x759318b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step90478 : Forces 17 181 15 [1,3,0,0,0,12,9,10,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(270,p 0x430a0c59d314918a40b51c5a8c4d13c618830c2),(271,p 0x430a0c59d314918a40b51c528c4d134618830c2),(270,p 0x85b318b2e5a923cb24418820c2),(540,p 0x1d64c62c5a942c91c318818c2)] ?_
  decide +kernel

theorem step90479 : Forces 17 181 15 [1,3,0,0,0,12,9,10,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(187,p 0x430a0c58e628c98940b49c5a4c4d13c618830c2),(374,p 0x430a0c58e628c96940b49c524c4d134618830c2),(187,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(560,p 0x759318b264a502c91c318818c2),(94,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step90480 : Forces 17 181 15 [1,3,0,0,0,12,9,10,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(467,p 0x42835841ab3ac98940b49c524c4d13c618830c2),(66,p 0x42835841ab3ac96940b49c524c44f2c518828c2),(134,p 0x42835841ab36c96940a49c4a4c44f2c418820c2),(800,p 0x35ad2a4a522c91c318818c2),(466,p 0x5494a42108)] ?_
  decide +kernel

theorem step90481 : Forces 17 181 15 [1,3,0,0,0,12,9,10,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x21418b32b96940a49c4a4c44f2c518828c2),(1,p 0xd98c5975494a04a4e3cb24318818c2),(1,p 0x19318b2e52523491c318818c2)] ?_
  decide +kernel

theorem step71688 : Forces 17 181 14 [1,3,0,0,0,12,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90475⟩, step90476⟩, step90477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90478⟩, step90479⟩, True.intro⟩, step90480⟩, step90481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53625 : Forces 17 181 13 [1,3,0,0,0,12,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71688
  decide +kernel

theorem step53626 : Forces 17 181 13 [1,3,0,0,0,0,9,10,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(275,p 0x861418b366292314816a3954d134518828c2),(27,p 0x861418b3262922d4816a39344f2c518828c2),(385,p 0x861398b325a922d4814a39344f2c518828c2),(357,p 0x42d98c5992d4914a4113cb24418820c2),(467,p 0x6d9318b16a50f2c91c318818c2),(330,p 0x162108)] ?_
  decide +kernel

theorem step90482 : Forces 17 181 15 [1,3,0,0,0,0,9,10,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90483 : Forces 17 181 15 [1,3,14,0,0,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step113896 : Forces 17 181 16 [1,3,0,14,0,0,9,10,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step113897 : Forces 17 181 16 [1,3,15,14,0,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144383 : Forces 17 181 17 [1,3,0,14,15,0,9,10,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144384 : Forces 17 181 17 [1,3,16,14,15,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167094 : Forces 17 181 18 [1,3,0,14,15,16,9,10,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167095 : Forces 17 181 18 [1,3,17,14,15,16,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167096 : Forces 17 181 18 [1,3,0,14,15,16,9,10,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 29 ?_
  decide +kernel

theorem step167097 : Forces 17 181 18 [1,3,0,14,15,16,9,10,0,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167098 : Forces 17 181 18 [1,3,0,14,15,16,9,10,0,12,8,0,17,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10a0c58d628c96940b49c4a4c2c518828c2),(1111,p 0x19318b2a4a501c318818c2),(555,p 0xc6304a521c318818c2)] ?_
  decide +kernel

theorem step144385 : Forces 17 181 17 [1,3,0,14,15,16,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167096⟩, True.intro⟩, True.intro⟩, step167097⟩, step167098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144386 : Forces 17 181 17 [1,3,0,14,15,0,9,10,16,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144387 : Forces 17 181 17 [1,3,0,14,15,0,9,10,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d6106ac6b5464b4a05a4e4c8314418834518828c2),(370,p 0x1ad6894a4318c1c318818c2),(1482,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144388 : Forces 17 181 17 [1,3,0,14,15,0,9,10,0,12,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113898 : Forces 17 181 16 [1,3,0,14,15,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144384⟩, True.intro⟩, True.intro⟩, step144385⟩, True.intro⟩, True.intro⟩, step144386⟩, True.intro⟩, True.intro⟩, step144387⟩, step144388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144389 : Forces 17 181 17 [1,3,0,14,0,15,9,10,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144390 : Forces 17 181 17 [1,3,16,14,0,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167099 : Forces 17 181 18 [1,3,0,14,16,15,9,10,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167100 : Forces 17 181 18 [1,3,17,14,16,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167101 : Forces 17 181 18 [1,3,0,14,16,15,9,10,17,12,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step167102 : Forces 17 181 18 [1,3,0,14,16,15,9,10,0,12,8,17,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835841ab20d519312816938a4984a4a34618830c2),(588,p 0xd6b44a521c318818c2),(1177,p 0x94a418c6)] ?_
  decide +kernel

theorem step167103 : Forces 17 181 18 [1,3,0,14,16,15,9,10,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144391 : Forces 17 181 17 [1,3,0,14,16,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167101⟩, True.intro⟩, True.intro⟩, step167102⟩, step167103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144392 : Forces 17 181 17 [1,3,0,14,0,15,9,10,16,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x2184f62c631431892239482c518828c2),(953,p 0x10b66316318a1e294824418820c2),(952,p 0xc630294a)] ?_
  decide +kernel

theorem step144393 : Forces 17 181 17 [1,3,0,14,0,15,9,10,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144394 : Forces 17 181 17 [1,3,0,14,0,15,9,10,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step113899 : Forces 17 181 16 [1,3,0,14,0,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144390⟩, True.intro⟩, step144391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144392⟩, True.intro⟩, True.intro⟩, step144393⟩, step144394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113900 : Forces 17 181 16 [1,3,0,14,0,0,9,10,15,12,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x10c28316398a18c48c620aa239482c518828c2),(641,p 0x42d98c58c62889e294824418820c2),(513,p 0x318c1a294a)] ?_
  decide +kernel

theorem step113901 : Forces 17 181 16 [1,3,0,14,0,0,9,10,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step113902 : Forces 17 181 16 [1,3,0,14,0,0,9,10,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1250,p 0x3263165494a079a29481c318818c2),(833,p 0x3263164c94a079629481c318818c2),(417,p 0x1a294a)] ?_
  decide +kernel

theorem step90484 : Forces 17 181 15 [1,3,0,14,0,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113897⟩, True.intro⟩, step113898⟩, step113899⟩, True.intro⟩, True.intro⟩, step113900⟩, True.intro⟩, True.intro⟩, step113901⟩, step113902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113903 : Forces 17 181 16 [1,3,0,0,14,0,9,10,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step113904 : Forces 17 181 16 [1,3,15,0,14,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144395 : Forces 17 181 17 [1,3,0,15,14,0,9,10,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144396 : Forces 17 181 17 [1,3,16,15,14,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167104 : Forces 17 181 18 [1,3,0,15,14,16,9,10,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167105 : Forces 17 181 18 [1,3,17,15,14,16,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167106 : Forces 17 181 18 [1,3,0,15,14,16,9,10,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 29 ?_
  decide +kernel

theorem step167107 : Forces 17 181 18 [1,3,0,15,14,16,9,10,0,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167108 : Forces 17 181 18 [1,3,0,15,14,16,9,10,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144397 : Forces 17 181 17 [1,3,0,15,14,16,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167106⟩, True.intro⟩, True.intro⟩, step167107⟩, step167108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144398 : Forces 17 181 17 [1,3,0,15,14,0,9,10,16,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144399 : Forces 17 181 17 [1,3,0,15,14,0,9,10,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d6106ac6b5464b4a05a4e4c8314418834518828c2),(370,p 0x1ad6894a4318c1c318818c2),(1482,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144400 : Forces 17 181 17 [1,3,0,15,14,0,9,10,0,12,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113905 : Forces 17 181 16 [1,3,0,15,14,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144396⟩, True.intro⟩, True.intro⟩, step144397⟩, True.intro⟩, True.intro⟩, step144398⟩, True.intro⟩, True.intro⟩, step144399⟩, step144400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144401 : Forces 17 181 17 [1,3,0,0,14,15,9,10,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step144402 : Forces 17 181 17 [1,3,16,0,14,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167109 : Forces 17 181 18 [1,3,0,16,14,15,9,10,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167110 : Forces 17 181 18 [1,3,17,16,14,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167111 : Forces 17 181 18 [1,3,0,16,14,15,9,10,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 29 ?_
  decide +kernel

theorem step167112 : Forces 17 181 18 [1,3,0,16,14,15,9,10,0,12,8,17,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835841ab20d519312816938a4984a4a34618830c2),(588,p 0xd6b44a521c318818c2),(1177,p 0x94a418c6)] ?_
  decide +kernel

theorem step167113 : Forces 17 181 18 [1,3,0,16,14,15,9,10,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144403 : Forces 17 181 17 [1,3,0,16,14,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167111⟩, True.intro⟩, True.intro⟩, step167112⟩, step167113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144404 : Forces 17 181 17 [1,3,0,0,14,15,9,10,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step144405 : Forces 17 181 17 [1,3,0,0,14,15,9,10,0,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144406 : Forces 17 181 17 [1,3,0,0,14,15,9,10,0,12,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113906 : Forces 17 181 16 [1,3,0,0,14,15,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144402⟩, step144403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144404⟩, True.intro⟩, True.intro⟩, step144405⟩, step144406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113907 : Forces 17 181 16 [1,3,0,0,14,0,9,10,15,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step113908 : Forces 17 181 16 [1,3,0,0,14,0,9,10,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x2141ac20d58e6a8c98940b49c992629134618830c2),(357,p 0x2141ac20d58d6a8c96940b49c990628f2c518828c2),(357,p 0x6b5a4c94a078c628b1c318818c2),(358,p 0x25290c63091c318818c2),(357,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step113909 : Forces 17 181 16 [1,3,0,0,14,0,9,10,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90485 : Forces 17 181 15 [1,3,0,0,14,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113904⟩, step113905⟩, True.intro⟩, step113906⟩, True.intro⟩, True.intro⟩, step113907⟩, True.intro⟩, True.intro⟩, step113908⟩, step113909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90486 : Forces 17 181 15 [1,3,0,0,0,14,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(445,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(667,p 0x6cc6304a522c91c318818c2),(444,p 0x162108)] ?_
  decide +kernel

theorem step90487 : Forces 17 181 15 [1,3,0,0,0,0,9,10,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90488 : Forces 17 181 15 [1,3,0,0,0,0,9,10,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step90489 : Forces 17 181 15 [1,3,0,0,0,0,9,10,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71689 : Forces 17 181 14 [1,3,0,0,0,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90483⟩, step90484⟩, step90485⟩, step90486⟩, True.intro⟩, True.intro⟩, step90487⟩, True.intro⟩, True.intro⟩, step90488⟩, step90489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53627 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71689
  decide +kernel

theorem step53628 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 9999 [(127,p 0x8506b0835675931281693954d134618830c2),(63,p 0x8506b08356759312816939344f2c518828c2),(569,p 0x8506b083566592d2814939344f2c518828c2),(507,p 0xd6b4b92948f2c91c318818c2),(1266,p 0x1525291a59218c6),(126,p 0x63182108)] ?_
  decide +kernel

theorem step53629 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x4283166572d2816939344f2c518828c2),(740,p 0x64c62cb94948f3491c318818c2),(371,p 0xc630a92948d2c91c318818c2),(741,p 0x5494a46962108)] ?_
  decide +kernel

theorem step28837 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53622⟩, step53623⟩, step53624⟩, step53625⟩, True.intro⟩, True.intro⟩, step53626⟩, step53627⟩, True.intro⟩, step53628⟩, step53629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12028 : Forces 17 181 11 [1,3,0,0,0,0,9,10,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28837
  decide +kernel

theorem step53630 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step53631 : Forces 17 181 13 [1,3,12,0,0,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

end Pure17L181
