import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88290 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,9,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step88291 : Forces 17 181 15 [1,3,14,12,0,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step109248 : Forces 17 181 16 [1,3,0,12,14,0,8,0,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109249 : Forces 17 181 16 [1,3,15,12,14,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137795 : Forces 17 181 17 [1,3,0,12,14,15,8,0,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step137796 : Forces 17 181 17 [1,3,16,12,14,15,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161750 : Forces 17 181 18 [1,3,0,12,14,15,8,16,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161751 : Forces 17 181 18 [1,3,17,12,14,15,8,16,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step161752 : Forces 17 181 18 [1,3,0,12,14,15,8,16,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step161753 : Forces 17 181 18 [1,3,0,12,14,15,8,16,0,9,10,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step161754 : Forces 17 181 18 [1,3,0,12,14,15,8,16,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137797 : Forces 17 181 17 [1,3,0,12,14,15,8,16,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161752⟩, True.intro⟩, True.intro⟩, step161753⟩, step161754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161755 : Forces 17 181 18 [1,3,0,12,14,15,8,0,16,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161756 : Forces 17 181 18 [1,3,17,12,14,15,8,0,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step161757 : Forces 17 181 18 [1,3,0,12,14,15,8,17,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step173725 : Forces 17 181 19 [1,3,0,12,14,15,8,0,16,9,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173726 : Forces 17 181 19 [1,3,18,12,14,15,8,0,16,9,10,17,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x39ad22420e)] ?_
  decide +kernel

theorem step173727 : Forces 17 181 19 [1,3,0,12,14,15,8,18,16,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step173728 : Forces 17 181 19 [1,3,0,12,14,15,8,0,16,9,10,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step161758 : Forces 17 181 18 [1,3,0,12,14,15,8,0,16,9,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161759 : Forces 17 181 18 [1,3,0,12,14,15,8,0,16,9,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137798 : Forces 17 181 17 [1,3,0,12,14,15,8,0,16,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161758⟩, step161759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137799 : Forces 17 181 17 [1,3,0,12,14,15,8,0,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137800 : Forces 17 181 17 [1,3,0,12,14,15,8,0,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109250 : Forces 17 181 16 [1,3,0,12,14,15,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137797⟩, step137798⟩, True.intro⟩, True.intro⟩, step137799⟩, step137800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137801 : Forces 17 181 17 [1,3,0,12,14,0,8,15,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137802 : Forces 17 181 17 [1,3,16,12,14,0,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161760 : Forces 17 181 18 [1,3,0,12,14,16,8,15,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161761 : Forces 17 181 18 [1,3,17,12,14,16,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step161762 : Forces 17 181 18 [1,3,0,12,14,16,8,15,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step173729 : Forces 17 181 19 [1,3,0,12,14,16,8,15,0,9,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173730 : Forces 17 181 19 [1,3,18,12,14,16,8,15,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 30 ?_
  decide +kernel

theorem step173731 : Forces 17 181 19 [1,3,0,12,14,16,8,15,18,9,10,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step173732 : Forces 17 181 19 [1,3,0,12,14,16,8,15,0,9,10,17,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step161763 : Forces 17 181 18 [1,3,0,12,14,16,8,15,0,9,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161764 : Forces 17 181 18 [1,3,0,12,14,16,8,15,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137803 : Forces 17 181 17 [1,3,0,12,14,16,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161762⟩, True.intro⟩, True.intro⟩, step161763⟩, step161764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161765 : Forces 17 181 18 [1,3,0,12,14,0,8,15,16,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step161766 : Forces 17 181 18 [1,3,17,12,14,0,8,15,16,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630318c)] ?_
  decide +kernel

theorem step161767 : Forces 17 181 18 [1,3,0,12,14,17,8,15,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step173733 : Forces 17 181 19 [1,3,0,12,14,0,8,15,16,9,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173734 : Forces 17 181 19 [1,3,18,12,14,0,8,15,16,9,10,17,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 48 ?_
  decide +kernel

theorem step173735 : Forces 17 181 19 [1,3,0,12,14,18,8,15,16,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 52 ?_
  decide +kernel

theorem step173736 : Forces 17 181 19 [1,3,0,12,14,0,8,15,16,9,10,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161768 : Forces 17 181 18 [1,3,0,12,14,0,8,15,16,9,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173734⟩, True.intro⟩, True.intro⟩, step173735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161769 : Forces 17 181 18 [1,3,0,12,14,0,8,15,16,9,10,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137804 : Forces 17 181 17 [1,3,0,12,14,0,8,15,16,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161766⟩, True.intro⟩, True.intro⟩, step161767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161768⟩, step161769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137805 : Forces 17 181 17 [1,3,0,12,14,0,8,15,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137806 : Forces 17 181 17 [1,3,0,12,14,0,8,15,0,9,10,0,16,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x85062c731464b4a05a4e4c831439882c518828c2),(555,p 0xc98c59525281e318a1c318818c2),(1111,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step109251 : Forces 17 181 16 [1,3,0,12,14,0,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137802⟩, True.intro⟩, True.intro⟩, step137803⟩, True.intro⟩, True.intro⟩, step137804⟩, True.intro⟩, True.intro⟩, step137805⟩, step137806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137807 : Forces 17 181 17 [1,3,0,12,14,0,8,0,15,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137808 : Forces 17 181 17 [1,3,16,12,14,0,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137809 : Forces 17 181 17 [1,3,0,12,14,16,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step137810 : Forces 17 181 17 [1,3,0,12,14,0,8,16,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step137811 : Forces 17 181 17 [1,3,0,12,14,0,8,0,15,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137812 : Forces 17 181 17 [1,3,0,12,14,0,8,0,15,9,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(1905,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step109252 : Forces 17 181 16 [1,3,0,12,14,0,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137808⟩, True.intro⟩, True.intro⟩, step137809⟩, True.intro⟩, step137810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137811⟩, step137812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137813 : Forces 17 181 17 [1,3,0,12,14,0,8,0,0,9,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e549314398834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e548314398834618830c2),(12,p 0x2141ac1cd58d6a8cae520e4c8314398834518828c2),(8,p 0x426b585d5250722398a24418820c2),(4,p 0x6b5a55121071e318a1c318818c2),(2,p 0x6b5a4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step137814 : Forces 17 181 17 [1,3,16,12,14,0,8,0,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137815 : Forces 17 181 17 [1,3,0,12,14,16,8,0,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step161770 : Forces 17 181 18 [1,3,0,12,14,0,8,16,0,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161771 : Forces 17 181 18 [1,3,17,12,14,0,8,16,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step161772 : Forces 17 181 18 [1,3,0,12,14,17,8,16,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step161773 : Forces 17 181 18 [1,3,0,12,14,0,8,16,17,9,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step161774 : Forces 17 181 18 [1,3,0,12,14,0,8,16,0,9,10,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step137816 : Forces 17 181 17 [1,3,0,12,14,0,8,16,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161771⟩, True.intro⟩, True.intro⟩, step161772⟩, True.intro⟩, True.intro⟩, step161773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137817 : Forces 17 181 17 [1,3,0,12,14,0,8,0,16,9,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137818 : Forces 17 181 17 [1,3,0,12,14,0,8,0,0,9,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e549314398834618830c2),(4,p 0xcae5a0e548314398834618830c2),(12,p 0xcae520e4c8314398834518828c2),(8,p 0x5d5250722398a24418820c2),(4,p 0x55121071e318a1c318818c2),(2,p 0x4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109253 : Forces 17 181 16 [1,3,0,12,14,0,8,0,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137814⟩, True.intro⟩, True.intro⟩, step137815⟩, True.intro⟩, step137816⟩, step137817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109254 : Forces 17 181 16 [1,3,0,12,14,0,8,0,0,9,10,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step88292 : Forces 17 181 15 [1,3,0,12,14,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109249⟩, True.intro⟩, True.intro⟩, step109250⟩, True.intro⟩, step109251⟩, step109252⟩, True.intro⟩, True.intro⟩, step109253⟩, step109254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109255 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109256 : Forces 17 181 16 [1,3,15,12,0,14,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137819 : Forces 17 181 17 [1,3,0,12,15,14,8,0,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step137820 : Forces 17 181 17 [1,3,16,12,15,14,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137821 : Forces 17 181 17 [1,3,0,12,15,14,8,16,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step161775 : Forces 17 181 18 [1,3,0,12,15,14,8,0,16,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161776 : Forces 17 181 18 [1,3,17,12,15,14,8,0,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step161777 : Forces 17 181 18 [1,3,0,12,15,14,8,17,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step161778 : Forces 17 181 18 [1,3,0,12,15,14,8,0,16,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161779 : Forces 17 181 18 [1,3,0,12,15,14,8,0,16,9,10,0,17,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x428316418a1ac4992d0716830941442083c718838c2),(667,p 0x74c62c631454941c420c24418820c2),(333,p 0x19318b22420e1c318818c2)] ?_
  decide +kernel

theorem step137822 : Forces 17 181 17 [1,3,0,12,15,14,8,0,16,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161778⟩, step161779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137823 : Forces 17 181 17 [1,3,0,12,15,14,8,0,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step137824 : Forces 17 181 17 [1,3,0,12,15,14,8,0,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109257 : Forces 17 181 16 [1,3,0,12,15,14,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137821⟩, step137822⟩, True.intro⟩, True.intro⟩, step137823⟩, step137824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137825 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step137826 : Forces 17 181 17 [1,3,16,12,0,14,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137827 : Forces 17 181 17 [1,3,0,12,16,14,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x861418b20c519312816938b4984a4a3c718838c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step137828 : Forces 17 181 17 [1,3,0,12,0,14,8,15,16,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(741,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step161780 : Forces 17 181 18 [1,3,0,12,0,14,8,15,0,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161781 : Forces 17 181 18 [1,3,17,12,0,14,8,15,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step161782 : Forces 17 181 18 [1,3,0,12,17,14,8,15,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x42835841ab20d51b312818938b4984a4a3c718838c2),(555,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step161783 : Forces 17 181 18 [1,3,0,12,0,14,8,15,17,9,10,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161784 : Forces 17 181 18 [1,3,0,12,0,14,8,15,0,9,10,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137829 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161781⟩, True.intro⟩, step161782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137830 : Forces 17 181 17 [1,3,0,12,0,14,8,15,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109258 : Forces 17 181 16 [1,3,0,12,0,14,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137826⟩, True.intro⟩, step137827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137828⟩, True.intro⟩, True.intro⟩, step137829⟩, step137830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137831 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step137832 : Forces 17 181 17 [1,3,16,12,0,14,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161785 : Forces 17 181 18 [1,3,0,12,16,14,8,0,15,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161786 : Forces 17 181 18 [1,3,17,12,16,14,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x216cc62c631454941c420c),(667,p 0x85b318b26420e)] ?_
  decide +kernel

theorem step161787 : Forces 17 181 18 [1,3,0,12,16,14,8,17,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316418a1cc48c620630e3c718838c2),(3,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step173737 : Forces 17 181 19 [1,3,0,12,16,14,8,0,15,9,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173738 : Forces 17 181 19 [1,3,18,12,16,14,8,0,15,9,10,17,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step173739 : Forces 17 181 19 [1,3,0,12,16,14,8,18,15,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step173740 : Forces 17 181 19 [1,3,0,12,16,14,8,0,15,9,10,17,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step161788 : Forces 17 181 18 [1,3,0,12,16,14,8,0,15,9,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161789 : Forces 17 181 18 [1,3,0,12,16,14,8,0,15,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137833 : Forces 17 181 17 [1,3,0,12,16,14,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161788⟩, step161789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137834 : Forces 17 181 17 [1,3,0,12,0,14,8,16,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step161790 : Forces 17 181 18 [1,3,0,12,0,14,8,0,15,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161791 : Forces 17 181 18 [1,3,17,12,0,14,8,0,15,9,10,16,0,6,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x20d69321071a2948),(1666,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step173741 : Forces 17 181 19 [1,3,0,12,17,14,8,0,15,9,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173742 : Forces 17 181 19 [1,3,18,12,17,14,8,0,15,9,10,16,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 50 ?_
  decide +kernel

theorem step173743 : Forces 17 181 19 [1,3,0,12,17,14,8,18,15,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173744 : Forces 17 181 19 [1,3,0,12,17,14,8,0,15,9,10,16,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step161792 : Forces 17 181 18 [1,3,0,12,17,14,8,0,15,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161793 : Forces 17 181 18 [1,3,0,12,0,14,8,17,15,9,10,16,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0d6106ac835435a92641483c718838c2),(445,p 0x2135ac1e294824418820c2),(222,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step161794 : Forces 17 181 18 [1,3,0,12,0,14,8,0,15,9,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step137835 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161791⟩, True.intro⟩, step161792⟩, True.intro⟩, True.intro⟩, step161793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137836 : Forces 17 181 17 [1,3,0,12,0,14,8,0,15,9,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109259 : Forces 17 181 16 [1,3,0,12,0,14,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137832⟩, True.intro⟩, step137833⟩, True.intro⟩, True.intro⟩, step137834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137835⟩, step137836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109260 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 10000 [(447,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(41,p 0x2141ac20d58e6a8cae5a0e25062239482c518828c2),(284,p 0x84d6b0ba6420e21061e294824418820c2),(407,p 0x1ad69544841c294a1c318818c2)] ?_
  decide +kernel

theorem step109261 : Forces 17 181 16 [1,3,0,12,0,14,8,0,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x10a0c58e628cae5a0e25062239482c518828c2),(667,p 0xe98c58c628baa4a0e21061e314824418820c2),(1000,p 0x32631655121071a29481c318818c2),(333,p 0x94a4294a)] ?_
  decide +kernel

theorem step88293 : Forces 17 181 15 [1,3,0,12,0,14,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109256⟩, True.intro⟩, step109257⟩, True.intro⟩, True.intro⟩, step109258⟩, step109259⟩, True.intro⟩, True.intro⟩, step109260⟩, step109261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109262 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step109263 : Forces 17 181 16 [1,3,15,12,0,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137837 : Forces 17 181 17 [1,3,0,12,15,0,8,14,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137838 : Forces 17 181 17 [1,3,16,12,15,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161795 : Forces 17 181 18 [1,3,0,12,15,16,8,14,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161796 : Forces 17 181 18 [1,3,17,12,15,16,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step161797 : Forces 17 181 18 [1,3,0,12,15,16,8,14,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step161798 : Forces 17 181 18 [1,3,0,12,15,16,8,14,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161799 : Forces 17 181 18 [1,3,0,12,15,16,8,14,0,9,10,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step137839 : Forces 17 181 17 [1,3,0,12,15,16,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161797⟩, True.intro⟩, True.intro⟩, step161798⟩, step161799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137840 : Forces 17 181 17 [1,3,0,12,15,0,8,14,16,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step161800 : Forces 17 181 18 [1,3,0,12,15,0,8,14,0,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161801 : Forces 17 181 18 [1,3,17,12,15,0,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step173745 : Forces 17 181 19 [1,3,0,12,15,17,8,14,0,9,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173746 : Forces 17 181 19 [1,3,18,12,15,17,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step173747 : Forces 17 181 19 [1,3,0,12,15,17,8,14,18,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step173748 : Forces 17 181 19 [1,3,0,12,15,17,8,14,0,9,10,16,18,6,5,2] [] Required := by
  refine collision 4 7 11 14 40 ?_
  decide +kernel

theorem step161802 : Forces 17 181 18 [1,3,0,12,15,17,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161803 : Forces 17 181 18 [1,3,0,12,15,0,8,14,17,9,10,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161804 : Forces 17 181 18 [1,3,0,12,15,0,8,14,0,9,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step137841 : Forces 17 181 17 [1,3,0,12,15,0,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161801⟩, True.intro⟩, True.intro⟩, step161802⟩, True.intro⟩, True.intro⟩, step161803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137842 : Forces 17 181 17 [1,3,0,12,15,0,8,14,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109264 : Forces 17 181 16 [1,3,0,12,15,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137838⟩, True.intro⟩, True.intro⟩, step137839⟩, True.intro⟩, True.intro⟩, step137840⟩, True.intro⟩, True.intro⟩, step137841⟩, step137842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137843 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step137844 : Forces 17 181 17 [1,3,16,12,0,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161805 : Forces 17 181 18 [1,3,0,12,16,15,8,14,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161806 : Forces 17 181 18 [1,3,17,12,16,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step161807 : Forces 17 181 18 [1,3,0,12,16,15,8,14,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step173749 : Forces 17 181 19 [1,3,0,12,16,15,8,14,0,9,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173750 : Forces 17 181 19 [1,3,18,12,16,15,8,14,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step173751 : Forces 17 181 19 [1,3,0,12,16,15,8,14,18,9,10,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step173752 : Forces 17 181 19 [1,3,0,12,16,15,8,14,0,9,10,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step161808 : Forces 17 181 18 [1,3,0,12,16,15,8,14,0,9,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161809 : Forces 17 181 18 [1,3,0,12,16,15,8,14,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step137845 : Forces 17 181 17 [1,3,0,12,16,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161807⟩, True.intro⟩, True.intro⟩, step161808⟩, step161809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137846 : Forces 17 181 17 [1,3,0,12,0,15,8,14,16,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(741,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step161810 : Forces 17 181 18 [1,3,0,12,0,15,8,14,0,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161811 : Forces 17 181 18 [1,3,17,12,0,15,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step173753 : Forces 17 181 19 [1,3,0,12,17,15,8,14,0,9,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173754 : Forces 17 181 19 [1,3,18,12,17,15,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step173755 : Forces 17 181 19 [1,3,0,12,17,15,8,14,18,9,10,16,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step173756 : Forces 17 181 19 [1,3,0,12,17,15,8,14,0,9,10,16,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step161812 : Forces 17 181 18 [1,3,0,12,17,15,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161813 : Forces 17 181 18 [1,3,0,12,0,15,8,14,17,9,10,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161814 : Forces 17 181 18 [1,3,0,12,0,15,8,14,0,9,10,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137847 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161811⟩, True.intro⟩, step161812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137848 : Forces 17 181 17 [1,3,0,12,0,15,8,14,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109265 : Forces 17 181 16 [1,3,0,12,0,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137844⟩, True.intro⟩, step137845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137846⟩, True.intro⟩, True.intro⟩, step137847⟩, step137848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109266 : Forces 17 181 16 [1,3,0,12,0,0,8,14,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step137849 : Forces 17 181 17 [1,3,0,12,0,0,8,14,0,9,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step137850 : Forces 17 181 17 [1,3,16,12,0,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161815 : Forces 17 181 18 [1,3,0,12,16,0,8,14,0,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161816 : Forces 17 181 18 [1,3,17,12,16,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step161817 : Forces 17 181 18 [1,3,0,12,16,17,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step161818 : Forces 17 181 18 [1,3,0,12,16,0,8,14,17,9,10,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step161819 : Forces 17 181 18 [1,3,0,12,16,0,8,14,0,9,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step137851 : Forces 17 181 17 [1,3,0,12,16,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161816⟩, True.intro⟩, True.intro⟩, step161817⟩, True.intro⟩, True.intro⟩, step161818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161820 : Forces 17 181 18 [1,3,0,12,0,16,8,14,0,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161821 : Forces 17 181 18 [1,3,17,12,0,16,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step173757 : Forces 17 181 19 [1,3,0,12,17,16,8,14,0,9,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173758 : Forces 17 181 19 [1,3,18,12,17,16,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step173759 : Forces 17 181 19 [1,3,0,12,17,16,8,14,18,9,10,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 41 ?_
  decide +kernel

theorem step173760 : Forces 17 181 19 [1,3,0,12,17,16,8,14,0,9,10,15,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step161822 : Forces 17 181 18 [1,3,0,12,17,16,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161823 : Forces 17 181 18 [1,3,0,12,0,16,8,14,17,9,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x8506b07b5635aa2239482c518828c2),(1111,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step161824 : Forces 17 181 18 [1,3,0,12,0,16,8,14,0,9,10,15,17,6,5,2] [] Required := by
  refine collision 5 8 11 14 38 ?_
  decide +kernel

theorem step137852 : Forces 17 181 17 [1,3,0,12,0,16,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161821⟩, True.intro⟩, step161822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137853 : Forces 17 181 17 [1,3,0,12,0,0,8,14,16,9,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137854 : Forces 17 181 17 [1,3,0,12,0,0,8,14,0,9,10,15,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109267 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137850⟩, True.intro⟩, step137851⟩, step137852⟩, True.intro⟩, True.intro⟩, step137853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109268 : Forces 17 181 16 [1,3,0,12,0,0,8,14,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(625,p 0xd98c58c628b94940949c89e294824418820c2),(833,p 0xc98c58a4a479629481c318818c2),(1458,p 0x1a294a)] ?_
  decide +kernel

theorem step88294 : Forces 17 181 15 [1,3,0,12,0,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109263⟩, True.intro⟩, step109264⟩, step109265⟩, True.intro⟩, True.intro⟩, step109266⟩, True.intro⟩, True.intro⟩, step109267⟩, step109268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109269 : Forces 17 181 16 [1,3,0,12,0,0,8,0,14,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step109270 : Forces 17 181 16 [1,3,15,12,0,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137855 : Forces 17 181 17 [1,3,0,12,15,0,8,0,14,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137856 : Forces 17 181 17 [1,3,16,12,15,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161825 : Forces 17 181 18 [1,3,0,12,15,16,8,0,14,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161826 : Forces 17 181 18 [1,3,17,12,15,16,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step161827 : Forces 17 181 18 [1,3,0,12,15,16,8,17,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step161828 : Forces 17 181 18 [1,3,0,12,15,16,8,0,14,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161829 : Forces 17 181 18 [1,3,0,12,15,16,8,0,14,9,10,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137857 : Forces 17 181 17 [1,3,0,12,15,16,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161828⟩, step161829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137858 : Forces 17 181 17 [1,3,0,12,15,0,8,16,14,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step161830 : Forces 17 181 18 [1,3,0,12,15,0,8,0,14,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161831 : Forces 17 181 18 [1,3,17,12,15,0,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step173761 : Forces 17 181 19 [1,3,0,12,15,17,8,0,14,9,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173762 : Forces 17 181 19 [1,3,18,12,15,17,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 49 ?_
  decide +kernel

theorem step173763 : Forces 17 181 19 [1,3,0,12,15,17,8,18,14,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173764 : Forces 17 181 19 [1,3,0,12,15,17,8,0,14,9,10,16,18,6,5,2] [] Required := by
  refine collision 4 7 11 14 40 ?_
  decide +kernel

theorem step161832 : Forces 17 181 18 [1,3,0,12,15,17,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161833 : Forces 17 181 18 [1,3,0,12,15,0,8,17,14,9,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step161834 : Forces 17 181 18 [1,3,0,12,15,0,8,0,14,9,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137859 : Forces 17 181 17 [1,3,0,12,15,0,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161831⟩, True.intro⟩, True.intro⟩, step161832⟩, True.intro⟩, step161833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137860 : Forces 17 181 17 [1,3,0,12,15,0,8,0,14,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109271 : Forces 17 181 16 [1,3,0,12,15,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137856⟩, True.intro⟩, True.intro⟩, step137857⟩, True.intro⟩, step137858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137859⟩, step137860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109272 : Forces 17 181 16 [1,3,0,12,0,15,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step109273 : Forces 17 181 16 [1,3,0,12,0,0,8,15,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step137861 : Forces 17 181 17 [1,3,0,12,0,0,8,0,14,9,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step137862 : Forces 17 181 17 [1,3,16,12,0,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161835 : Forces 17 181 18 [1,3,0,12,16,0,8,0,14,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161836 : Forces 17 181 18 [1,3,17,12,16,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 48 ?_
  decide +kernel

theorem step161837 : Forces 17 181 18 [1,3,0,12,16,17,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step161838 : Forces 17 181 18 [1,3,0,12,16,0,8,17,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161839 : Forces 17 181 18 [1,3,0,12,16,0,8,0,14,9,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step137863 : Forces 17 181 17 [1,3,0,12,16,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161836⟩, True.intro⟩, True.intro⟩, step161837⟩, True.intro⟩, step161838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161840 : Forces 17 181 18 [1,3,0,12,0,16,8,0,14,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161841 : Forces 17 181 18 [1,3,17,12,0,16,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 33 ?_
  decide +kernel

theorem step161842 : Forces 17 181 18 [1,3,0,12,17,16,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 33 ?_
  decide +kernel

theorem step161843 : Forces 17 181 18 [1,3,0,12,0,16,8,17,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161844 : Forces 17 181 18 [1,3,0,12,0,16,8,0,14,9,10,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137864 : Forces 17 181 17 [1,3,0,12,0,16,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161841⟩, True.intro⟩, step161842⟩, True.intro⟩, True.intro⟩, step161843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137865 : Forces 17 181 17 [1,3,0,12,0,0,8,16,14,9,10,15,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x2141ac1cd58d6a89a239482c518828c2),(953,p 0x84d6b089e294824418820c2),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step137866 : Forces 17 181 17 [1,3,0,12,0,0,8,0,14,9,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41caa6394834618830c2),(4,p 0x5cb41caa2394834618830c2),(12,p 0x5ca41c9a2394834518828c2),(8,p 0x54941c89e294824418820c2),(4,p 0x1121071e314a1c318818c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step109274 : Forces 17 181 16 [1,3,0,12,0,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137862⟩, True.intro⟩, step137863⟩, step137864⟩, True.intro⟩, step137865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109275 : Forces 17 181 16 [1,3,0,12,0,0,8,0,14,9,10,0,15,6,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0c58d62863125cb41c9a239482c518828c2),(800,p 0x74c62c631454941c89e314824418820c2),(267,p 0x3663164c841c79a294824418820c2),(800,p 0x1a294a)] ?_
  decide +kernel

theorem step88295 : Forces 17 181 15 [1,3,0,12,0,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109270⟩, True.intro⟩, step109271⟩, step109272⟩, True.intro⟩, step109273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109274⟩, step109275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109276 : Forces 17 181 16 [1,3,0,12,0,0,8,0,0,9,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step109277 : Forces 17 181 16 [1,3,15,12,0,0,8,0,0,9,10,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137867 : Forces 17 181 17 [1,3,0,12,15,0,8,0,0,9,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e549314398834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e548314398834618830c2),(12,p 0x2141ac1cd58d6a8cae520e4c8314398834518828c2),(8,p 0x426b585d5250722398a24418820c2),(4,p 0x6b5a55121071e318a1c318818c2),(2,p 0x6b5a4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step137868 : Forces 17 181 17 [1,3,16,12,15,0,8,0,0,9,10,14,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137869 : Forces 17 181 17 [1,3,0,12,15,16,8,0,0,9,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step137870 : Forces 17 181 17 [1,3,0,12,15,0,8,16,0,9,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step137871 : Forces 17 181 17 [1,3,0,12,15,0,8,0,16,9,10,14,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8506b0835639aa2e5a0e4c8314398834518828c2),(416,p 0x42835839ab2e520e44731439882c518828c2),(2084,p 0x10840631818c6)] ?_
  decide +kernel

theorem step137872 : Forces 17 181 17 [1,3,0,12,15,0,8,0,0,9,10,14,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109278 : Forces 17 181 16 [1,3,0,12,15,0,8,0,0,9,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step137867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137868⟩, True.intro⟩, True.intro⟩, step137869⟩, True.intro⟩, step137870⟩, step137871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109279 : Forces 17 181 16 [1,3,0,12,0,15,8,0,0,9,10,14,0,6,5,2] [] Required := by
  refine priced 10000 [(452,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(113,p 0x2141ac20d58e6a8cae520e25062239482c518828c2),(452,p 0x1ad69544841c294a1c318818c2),(282,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step109280 : Forces 17 181 16 [1,3,0,12,0,0,8,15,0,9,10,14,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x2141ac20d58e6a8c96940b49c9a2394834518828c2),(344,p 0x6b5a25291e294a1c318818c2),(2069,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step109281 : Forces 17 181 16 [1,3,0,12,0,0,8,0,15,9,10,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109282 : Forces 17 181 16 [1,3,0,12,0,0,8,0,0,9,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41caa6394834618830c2),(4,p 0x195cb41caa2394834618830c2),(12,p 0x195ca41c9a2394834518828c2),(8,p 0x1754941c89e294824418820c2),(4,p 0x55121071e314a1c318818c2),(2,p 0x1321081a294a1c318818c2)] ?_
  decide +kernel

theorem step88296 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,9,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109277⟩, True.intro⟩, step109278⟩, step109279⟩, True.intro⟩, step109280⟩, step109281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
