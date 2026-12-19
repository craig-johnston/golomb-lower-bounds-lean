import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53675 : Forces 17 181 13 [1,3,0,0,0,0,10,9,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931281693954cf34618830c2),(4,p 0x10c283166d92d2816939544f34618830c2),(12,p 0x10c273166d92d2814939344f34518828c2),(8,p 0x10b6631665729281293913cb24418820c2),(4,p 0x1b64c62cb94948f3491c318818c2),(2,p 0x6cc630a92948d2c91c318818c2)] ?_
  decide +kernel

theorem step53676 : Forces 17 181 13 [1,3,12,0,0,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a46962108)] ?_
  decide +kernel

theorem step90602 : Forces 17 181 15 [1,3,0,12,0,0,10,9,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step90603 : Forces 17 181 15 [1,3,14,12,0,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61525291a294a)] ?_
  decide +kernel

theorem step90604 : Forces 17 181 15 [1,3,0,12,14,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(132,p 0x430a0c59b64c4a05a4e54931441883c618830c2),(263,p 0x4309cc59964b4a0524e4c831439882c518828c2),(526,p 0x4309cc5995cb4a0524e4c831439882c518828c2),(395,p 0x36c98c5974c94a0398c1c318818c2)] ?_
  decide +kernel

theorem step114169 : Forces 17 181 16 [1,3,0,12,0,14,10,9,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step114170 : Forces 17 181 16 [1,3,15,12,0,14,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step114171 : Forces 17 181 16 [1,3,0,12,15,14,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10c283166d9312816938a4984a4a34618830c2),(445,p 0x861418b36c96940b49c524c34618830c2),(222,p 0x42d98c5995ca4a04a4e24418820c2),(222,p 0x1b318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step114172 : Forces 17 181 16 [1,3,0,12,0,14,10,9,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step144791 : Forces 17 181 17 [1,3,0,12,0,14,10,9,0,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144792 : Forces 17 181 17 [1,3,16,12,0,14,10,9,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step167419 : Forces 17 181 18 [1,3,0,12,16,14,10,9,0,15,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167420 : Forces 17 181 18 [1,3,17,12,16,14,10,9,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step167421 : Forces 17 181 18 [1,3,0,12,16,14,10,9,17,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 40 ?_
  decide +kernel

theorem step167422 : Forces 17 181 18 [1,3,0,12,16,14,10,9,0,15,8,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step167423 : Forces 17 181 18 [1,3,0,12,16,14,10,9,0,15,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144793 : Forces 17 181 17 [1,3,0,12,16,14,10,9,0,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167421⟩, True.intro⟩, True.intro⟩, step167422⟩, step167423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144794 : Forces 17 181 17 [1,3,0,12,0,14,10,9,16,15,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d6286312318826414834618830c2),(1,p 0x2184e62c631431892239482c518828c2),(2,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step144795 : Forces 17 181 17 [1,3,0,12,0,14,10,9,0,15,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144796 : Forces 17 181 17 [1,3,0,12,0,14,10,9,0,15,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114173 : Forces 17 181 16 [1,3,0,12,0,14,10,9,0,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144792⟩, True.intro⟩, step144793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144794⟩, True.intro⟩, True.intro⟩, step144795⟩, step144796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114174 : Forces 17 181 16 [1,3,0,12,0,14,10,9,0,0,8,15,0,6,5,2] [] Required := by
  refine priced 10000 [(339,p 0x2141ac20d59d64c4a05a4e292626414834618830c2),(339,p 0x2141ac20d59b64b4a05a4e252622414834518828c2),(678,p 0x1ad6974c94a0294a1c318818c2),(169,p 0x6b5a5494a4294a1c318818c2)] ?_
  decide +kernel

theorem step114175 : Forces 17 181 16 [1,3,0,12,0,14,10,9,0,0,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x109ec5995cb4a0524e25262239482c518828c2),(834,p 0x3263165ca4a4314a1c318818c2)] ?_
  decide +kernel

theorem step90605 : Forces 17 181 15 [1,3,0,12,0,14,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114170⟩, True.intro⟩, step114171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114172⟩, step114173⟩, True.intro⟩, step114174⟩, step114175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90606 : Forces 17 181 15 [1,3,0,12,0,0,10,9,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(77,p 0x430a0c599314916a40b51c9a2394834518828c2),(846,p 0x4309cc599314916a40b51c9a239482c518828c2),(154,p 0x10b263165ca52489a294824418820c2),(77,p 0x3263162d4a1e294a1c318818c2),(154,p 0x6318294a1a294a1c318818c2)] ?_
  decide +kernel

theorem step114176 : Forces 17 181 16 [1,3,0,12,0,0,10,9,0,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114177 : Forces 17 181 16 [1,3,15,12,0,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144797 : Forces 17 181 17 [1,3,0,12,15,0,10,9,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144798 : Forces 17 181 17 [1,3,16,12,15,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step167424 : Forces 17 181 18 [1,3,0,12,15,16,10,9,0,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167425 : Forces 17 181 18 [1,3,17,12,15,16,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167426 : Forces 17 181 18 [1,3,0,12,15,16,10,9,17,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 31 ?_
  decide +kernel

theorem step175818 : Forces 17 181 19 [1,3,0,12,15,16,10,9,0,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175819 : Forces 17 181 19 [1,3,18,12,15,16,10,9,0,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175820 : Forces 17 181 19 [1,3,0,12,15,16,10,9,18,14,8,17,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 41 ?_
  decide +kernel

theorem step175821 : Forces 17 181 19 [1,3,0,12,15,16,10,9,0,14,8,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step167427 : Forces 17 181 18 [1,3,0,12,15,16,10,9,0,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167428 : Forces 17 181 18 [1,3,0,12,15,16,10,9,0,14,8,0,17,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10a0c58d628c96940b49c4a4c2c518828c2),(1111,p 0x19318b2a4a501c318818c2),(555,p 0xc6304a521c318818c2)] ?_
  decide +kernel

theorem step144799 : Forces 17 181 17 [1,3,0,12,15,16,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167426⟩, True.intro⟩, True.intro⟩, step167427⟩, step167428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144800 : Forces 17 181 17 [1,3,0,12,15,0,10,9,16,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144801 : Forces 17 181 17 [1,3,0,12,15,0,10,9,0,14,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d6106ac6b5464b4a05a4e4c8314418834518828c2),(370,p 0x1ad6894a4318c1c318818c2),(1482,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144802 : Forces 17 181 17 [1,3,0,12,15,0,10,9,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114178 : Forces 17 181 16 [1,3,0,12,15,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144798⟩, True.intro⟩, True.intro⟩, step144799⟩, True.intro⟩, True.intro⟩, step144800⟩, True.intro⟩, True.intro⟩, step144801⟩, step144802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144803 : Forces 17 181 17 [1,3,0,12,0,15,10,9,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144804 : Forces 17 181 17 [1,3,16,12,0,15,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step167429 : Forces 17 181 18 [1,3,0,12,16,15,10,9,0,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167430 : Forces 17 181 18 [1,3,17,12,16,15,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167431 : Forces 17 181 18 [1,3,0,12,16,15,10,9,17,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 31 ?_
  decide +kernel

theorem step167432 : Forces 17 181 18 [1,3,0,12,16,15,10,9,0,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167433 : Forces 17 181 18 [1,3,0,12,16,15,10,9,0,14,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144805 : Forces 17 181 17 [1,3,0,12,16,15,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167431⟩, True.intro⟩, True.intro⟩, step167432⟩, step167433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144806 : Forces 17 181 17 [1,3,0,12,0,15,10,9,16,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step144807 : Forces 17 181 17 [1,3,0,12,0,15,10,9,0,14,8,16,0,6,5,2] [] Required := by
  refine priced 10004 [(500,p 0x10a0d6106ac735464c4a05a4e292626414834618830c2),(167,p 0x10a0d6106ac6b5464b4a05a4e25262239482c518828c2),(333,p 0x6b5a4c94a0294a1c318818c2),(500,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step144808 : Forces 17 181 17 [1,3,0,12,0,15,10,9,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step114179 : Forces 17 181 16 [1,3,0,12,0,15,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144804⟩, True.intro⟩, step144805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144806⟩, True.intro⟩, True.intro⟩, step144807⟩, step144808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114180 : Forces 17 181 16 [1,3,0,12,0,0,10,9,15,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c6249a239482c518828c2),(417,p 0x42c98c58c62889a294824418820c2),(417,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114181 : Forces 17 181 16 [1,3,0,12,0,0,10,9,0,14,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114182 : Forces 17 181 16 [1,3,0,12,0,0,10,9,0,14,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1250,p 0x3263165494a079a29481c318818c2),(833,p 0x3263164c94a079629481c318818c2),(417,p 0x1a294a)] ?_
  decide +kernel

theorem step90607 : Forces 17 181 15 [1,3,0,12,0,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114177⟩, True.intro⟩, step114178⟩, step114179⟩, True.intro⟩, True.intro⟩, step114180⟩, True.intro⟩, True.intro⟩, step114181⟩, step114182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90608 : Forces 17 181 15 [1,3,0,12,0,0,10,9,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x42835841ab32c96940a49c9a239482c518828c2),(1,p 0x1ad69725291e294a1c318818c2),(4,p 0x2a4a5234529418c6),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step90609 : Forces 17 181 15 [1,3,0,12,0,0,10,9,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 9998 [(833,p 0x21418b32b96940a49c9a2394834518828c2),(278,p 0x1b318b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step71704 : Forces 17 181 14 [1,3,0,12,0,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90603⟩, True.intro⟩, step90604⟩, step90605⟩, True.intro⟩, True.intro⟩, step90606⟩, step90607⟩, True.intro⟩, step90608⟩, step90609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53677 : Forces 17 181 13 [1,3,0,12,0,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71704
  decide +kernel

theorem step90610 : Forces 17 181 15 [1,3,0,0,12,0,10,9,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step90611 : Forces 17 181 15 [1,3,14,0,12,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a9294863182108)] ?_
  decide +kernel

theorem step90612 : Forces 17 181 15 [1,3,0,14,12,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(132,p 0x430a0c59b64c4a05a4e54931441883c618830c2),(263,p 0x4309cc59964b4a0524e4c831439882c518828c2),(526,p 0x4309cc5995cb4a0524e4c831439882c518828c2),(395,p 0x36c98c5974c94a0398c1c318818c2)] ?_
  decide +kernel

theorem step90613 : Forces 17 181 15 [1,3,0,0,12,14,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(217,p 0x430a0c59b64c4a05a4e292612929134618830c2),(218,p 0x430a0c59b64b4a05a4e292612929134518828c2),(217,p 0x2184e62ccae5a50292712930f2c518828c2),(1087,p 0x759318b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step90614 : Forces 17 181 15 [1,3,0,0,12,0,10,9,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40b51c990628f2c518828c2),(834,p 0x3ac98c58b52878c628b1c318818c2)] ?_
  decide +kernel

theorem step114183 : Forces 17 181 16 [1,3,0,0,12,0,10,9,0,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114184 : Forces 17 181 16 [1,3,15,0,12,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144809 : Forces 17 181 17 [1,3,0,15,12,0,10,9,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144810 : Forces 17 181 17 [1,3,16,15,12,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step144811 : Forces 17 181 17 [1,3,0,15,12,16,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(370,p 0x861418b1ac519312816938a4984a4a34618830c2),(371,p 0x4309cc58c628b96940a49c4a4c2c518828c2),(740,p 0x759318b264a501c318818c2)] ?_
  decide +kernel

theorem step144812 : Forces 17 181 17 [1,3,0,15,12,0,10,9,16,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144813 : Forces 17 181 17 [1,3,0,15,12,0,10,9,0,14,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d6106ac6b5464b4a05a4e4c8314418834518828c2),(370,p 0x1ad6894a4318c1c318818c2),(1482,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144814 : Forces 17 181 17 [1,3,0,15,12,0,10,9,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114185 : Forces 17 181 16 [1,3,0,15,12,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144810⟩, True.intro⟩, True.intro⟩, step144811⟩, True.intro⟩, True.intro⟩, step144812⟩, True.intro⟩, True.intro⟩, step144813⟩, step144814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114186 : Forces 17 181 16 [1,3,0,0,12,15,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x2185062c731464b4a05a4e292612929134618830c2),(555,p 0x1d64c62ca92940b1c318818c2),(556,p 0x1d64c62c992940b1c318818c2)] ?_
  decide +kernel

theorem step114187 : Forces 17 181 16 [1,3,0,0,12,0,10,9,15,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step114188 : Forces 17 181 16 [1,3,0,0,12,0,10,9,0,14,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(357,p 0x2141ac20d58e6a8c98940b49c992629134618830c2),(357,p 0x2141ac20d58d6a8c96940b49c990628f2c518828c2),(357,p 0x6b5a4c94a078c628b1c318818c2),(358,p 0x25290c63091c318818c2),(357,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step114189 : Forces 17 181 16 [1,3,0,0,12,0,10,9,0,14,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90615 : Forces 17 181 15 [1,3,0,0,12,0,10,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114184⟩, step114185⟩, True.intro⟩, step114186⟩, True.intro⟩, True.intro⟩, step114187⟩, True.intro⟩, True.intro⟩, step114188⟩, step114189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90616 : Forces 17 181 15 [1,3,0,0,12,0,10,9,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 10006 [(227,p 0x42835841ab3ac98940b49c992629134618830c2),(228,p 0x42835841ab36c98940b49c992629134618830c2),(303,p 0x42835841ab32c96940b49c990628f2c518828c2),(151,p 0x6b5a5ca4a478c62891c318818c2),(76,p 0x1ad69725290c63091c318818c2),(303,p 0x1725290c63091c318818c2),(76,p 0x1525290c63091c318818c2)] ?_
  decide +kernel

theorem step90617 : Forces 17 181 15 [1,3,0,0,12,0,10,9,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x21418b32b96940b49c990628f2c518828c2),(740,p 0xc98c5975494a078c628b1c318818c2),(371,p 0x18c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step71705 : Forces 17 181 14 [1,3,0,0,12,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90611⟩, step90612⟩, True.intro⟩, step90613⟩, True.intro⟩, True.intro⟩, step90614⟩, step90615⟩, True.intro⟩, step90616⟩, step90617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53678 : Forces 17 181 13 [1,3,0,0,12,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71705
  decide +kernel

theorem step53679 : Forces 17 181 13 [1,3,0,0,0,12,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10006 [(563,p 0x861418b3ac98940b49c524c4d134618830c2),(62,p 0x42d98c5995ca4a04a4e3cd24418820c2),(188,p 0x42c98c5975494a04a4e34b24418820c2),(62,p 0x2164c62cbaa4a5034b24318818c2),(313,p 0x1d64c62cba64a502c91c318818c2),(187,p 0x1b318c2e4a522c91c318818c2),(125,p 0x2108)] ?_
  decide +kernel

theorem step53680 : Forces 17 181 13 [1,3,0,0,0,0,10,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(115,p 0x861418b326292314816a3954d134618830c2),(115,p 0x861418b3262922d4816a39344f2c518828c2),(575,p 0x861398b3262922d4816a39344f2c518828c2),(229,p 0x216cc62cb96a4913cb24418820c2),(115,p 0x1b64c62cb94a48f3491c318818c2),(230,p 0x6d9318b16a50f2c91c318818c2)] ?_
  decide +kernel

theorem step90618 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90619 : Forces 17 181 15 [1,3,14,0,0,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step114190 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114191 : Forces 17 181 16 [1,3,15,14,0,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144815 : Forces 17 181 17 [1,3,0,14,15,0,10,9,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144816 : Forces 17 181 17 [1,3,16,14,15,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167434 : Forces 17 181 18 [1,3,0,14,15,16,10,9,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167435 : Forces 17 181 18 [1,3,17,14,15,16,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167436 : Forces 17 181 18 [1,3,0,14,15,16,10,9,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 29 ?_
  decide +kernel

theorem step167437 : Forces 17 181 18 [1,3,0,14,15,16,10,9,0,12,8,17,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816938a4984a4a34618830c2),(666,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step167438 : Forces 17 181 18 [1,3,0,14,15,16,10,9,0,12,8,0,17,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10a0c58d628c96940b49c4a4c2c518828c2),(1111,p 0x19318b2a4a501c318818c2),(555,p 0xc6304a521c318818c2)] ?_
  decide +kernel

theorem step144817 : Forces 17 181 17 [1,3,0,14,15,16,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167436⟩, True.intro⟩, True.intro⟩, step167437⟩, step167438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144818 : Forces 17 181 17 [1,3,0,14,15,0,10,9,16,12,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step144819 : Forces 17 181 17 [1,3,0,14,15,0,10,9,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144820 : Forces 17 181 17 [1,3,0,14,15,0,10,9,0,12,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114192 : Forces 17 181 16 [1,3,0,14,15,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144816⟩, True.intro⟩, True.intro⟩, step144817⟩, True.intro⟩, True.intro⟩, step144818⟩, True.intro⟩, True.intro⟩, step144819⟩, step144820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144821 : Forces 17 181 17 [1,3,0,14,0,15,10,9,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144822 : Forces 17 181 17 [1,3,16,14,0,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167439 : Forces 17 181 18 [1,3,0,14,16,15,10,9,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167440 : Forces 17 181 18 [1,3,17,14,16,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167441 : Forces 17 181 18 [1,3,0,14,16,15,10,9,17,12,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(465,p 0x861418b1cc50c624631034618830c2),(698,p 0x216cc62c631424418820c2),(232,p 0xc63018c6)] ?_
  decide +kernel

theorem step167442 : Forces 17 181 18 [1,3,0,14,16,15,10,9,0,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167443 : Forces 17 181 18 [1,3,0,14,16,15,10,9,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144823 : Forces 17 181 17 [1,3,0,14,16,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167441⟩, True.intro⟩, True.intro⟩, step167442⟩, step167443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144824 : Forces 17 181 17 [1,3,0,14,0,15,10,9,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step144825 : Forces 17 181 17 [1,3,0,14,0,15,10,9,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 10004 [(500,p 0x10a0d6106ac735464c4a05a4e292626414834618830c2),(167,p 0x10a0d6106ac6b5464b4a05a4e25262239482c518828c2),(333,p 0x6b5a4c94a0294a1c318818c2),(500,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step144826 : Forces 17 181 17 [1,3,0,14,0,15,10,9,0,12,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114193 : Forces 17 181 16 [1,3,0,14,0,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144822⟩, True.intro⟩, step144823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144824⟩, True.intro⟩, True.intro⟩, step144825⟩, step144826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114194 : Forces 17 181 16 [1,3,0,14,0,0,10,9,15,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c6249a239482c518828c2),(417,p 0x42c98c58c62889a294824418820c2),(417,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114195 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114196 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(1250,p 0x3263165494a079a29481c318818c2),(833,p 0x3263164c94a079629481c318818c2),(417,p 0x1a294a)] ?_
  decide +kernel

theorem step90620 : Forces 17 181 15 [1,3,0,14,0,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114191⟩, True.intro⟩, step114192⟩, step114193⟩, True.intro⟩, True.intro⟩, step114194⟩, True.intro⟩, True.intro⟩, step114195⟩, step114196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114197 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114198 : Forces 17 181 16 [1,3,15,0,14,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step144827 : Forces 17 181 17 [1,3,0,15,14,0,10,9,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144828 : Forces 17 181 17 [1,3,16,15,14,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167444 : Forces 17 181 18 [1,3,0,15,14,16,10,9,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167445 : Forces 17 181 18 [1,3,17,15,14,16,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167446 : Forces 17 181 18 [1,3,0,15,14,16,10,9,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 29 ?_
  decide +kernel

theorem step167447 : Forces 17 181 18 [1,3,0,15,14,16,10,9,0,12,8,17,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835841ab20d519312816938a4984a4a34618830c2),(588,p 0xd6b44a521c318818c2),(1177,p 0x94a418c6)] ?_
  decide +kernel

theorem step167448 : Forces 17 181 18 [1,3,0,15,14,16,10,9,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144829 : Forces 17 181 17 [1,3,0,15,14,16,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167446⟩, True.intro⟩, True.intro⟩, step167447⟩, step167448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144830 : Forces 17 181 17 [1,3,0,15,14,0,10,9,16,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144831 : Forces 17 181 17 [1,3,0,15,14,0,10,9,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144832 : Forces 17 181 17 [1,3,0,15,14,0,10,9,0,12,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114199 : Forces 17 181 16 [1,3,0,15,14,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144828⟩, True.intro⟩, True.intro⟩, step144829⟩, True.intro⟩, True.intro⟩, step144830⟩, True.intro⟩, True.intro⟩, step144831⟩, step144832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144833 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step144834 : Forces 17 181 17 [1,3,16,0,14,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167449 : Forces 17 181 18 [1,3,0,16,14,15,10,9,0,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167450 : Forces 17 181 18 [1,3,17,16,14,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167451 : Forces 17 181 18 [1,3,0,16,14,15,10,9,17,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 29 ?_
  decide +kernel

theorem step167452 : Forces 17 181 18 [1,3,0,16,14,15,10,9,0,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167453 : Forces 17 181 18 [1,3,0,16,14,15,10,9,0,12,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144835 : Forces 17 181 17 [1,3,0,16,14,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167451⟩, True.intro⟩, True.intro⟩, step167452⟩, step167453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144836 : Forces 17 181 17 [1,3,0,0,14,15,10,9,16,12,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step144837 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,12,8,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(1,p 0x1294891c318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step144838 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,12,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114200 : Forces 17 181 16 [1,3,0,0,14,15,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144834⟩, step144835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144836⟩, True.intro⟩, True.intro⟩, step144837⟩, step144838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114201 : Forces 17 181 16 [1,3,0,0,14,0,10,9,15,12,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(243,p 0x2185062c8314318918c40c61cb92629134618830c2),(97,p 0x10c28316358a18c48c620990628f2c518828c2),(971,p 0x42d98c58c62888e628b24418820c2),(388,p 0x631818c61218c6)] ?_
  decide +kernel

theorem step114202 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,12,8,15,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d58e6a8c98940b49c990628f2c518828c2),(5,p 0x6b5a25290c63091c318818c2),(4,p 0x94a42108)] ?_
  decide +kernel

theorem step114203 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,12,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90621 : Forces 17 181 15 [1,3,0,0,14,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114198⟩, step114199⟩, True.intro⟩, step114200⟩, True.intro⟩, True.intro⟩, step114201⟩, True.intro⟩, True.intro⟩, step114202⟩, step114203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90622 : Forces 17 181 15 [1,3,0,0,0,14,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58f628c98940b49c524c4d134618830c2),(476,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(477,p 0x6cc6304a522c91c318818c2),(476,p 0x162108)] ?_
  decide +kernel

theorem step90623 : Forces 17 181 15 [1,3,0,0,0,0,10,9,14,12,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90624 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,12,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step90625 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71706 : Forces 17 181 14 [1,3,0,0,0,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90619⟩, step90620⟩, step90621⟩, step90622⟩, True.intro⟩, True.intro⟩, step90623⟩, True.intro⟩, True.intro⟩, step90624⟩, step90625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53681 : Forces 17 181 13 [1,3,0,0,0,0,10,9,0,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71706
  decide +kernel

theorem step53682 : Forces 17 181 13 [1,3,0,0,0,0,10,9,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 9999 [(127,p 0x8506b0835675931281693954d134618830c2),(63,p 0x8506b08356759312816939344f2c518828c2),(569,p 0x8506b083566592d2814939344f2c518828c2),(507,p 0xd6b4b92948f2c91c318818c2),(1266,p 0x1525291a59218c6),(126,p 0x63182108)] ?_
  decide +kernel

theorem step53683 : Forces 17 181 13 [1,3,0,0,0,0,10,9,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x4283166572d2816939344f2c518828c2),(740,p 0x64c62cb94948f3491c318818c2),(371,p 0xc630a92948d2c91c318818c2),(741,p 0x5494a46962108)] ?_
  decide +kernel

theorem step28843 : Forces 17 181 12 [1,3,0,0,0,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53676⟩, step53677⟩, step53678⟩, step53679⟩, True.intro⟩, True.intro⟩, step53680⟩, step53681⟩, True.intro⟩, step53682⟩, step53683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12038 : Forces 17 181 11 [1,3,0,0,0,0,10,9,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28843
  decide +kernel

theorem step12039 : Forces 17 181 11 [1,3,0,0,0,0,0,9,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(109,p 0x10c283166cc52462905d54d134618830c2),(383,p 0x10c283166cc52462905d54cf34618830c2),(218,p 0x10c2731664c5245a9055344d2c518828c2),(164,p 0x10b663165cb52452904d134b24418820c2),(110,p 0x10b263165cb52452904cf34b24418820c2),(54,p 0x6d9318b2e529244f3491c318818c2),(110,p 0x6cc63052943cd2c91c318818c2)] ?_
  decide +kernel

theorem step53684 : Forces 17 181 13 [1,3,0,0,0,0,0,9,0,10,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a3262505d54cf34618830c2),(4,p 0x10c28316358a325a505d544f34618830c2),(12,p 0x10c27316358a325a5055344f34518828c2),(8,p 0x10b66316318a2e52504d13cb24418820c2),(4,p 0x1b64c62c525244f3491c318818c2),(2,p 0x6cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step53685 : Forces 17 181 13 [1,3,12,0,0,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291e6962108)] ?_
  decide +kernel

theorem step53686 : Forces 17 181 13 [1,3,0,12,0,0,0,9,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x861418b1cc51931282eaa2414834618830c2),(555,p 0x859318b18c51729282289a294824418820c2),(556,p 0x739c294a)] ?_
  decide +kernel

end Pure17L181
