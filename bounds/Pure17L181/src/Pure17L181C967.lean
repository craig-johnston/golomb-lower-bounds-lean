import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88297 : Forces 17 181 15 [1,3,0,12,0,0,8,0,0,9,10,0,14,6,5,2] [] Required := by
  refine priced 9999 [(1176,p 0x21358b18c51754a41c89e39482c418820c2),(589,p 0x18c61544841c79629481c318818c2),(588,p 0x1321081a294a)] ?_
  decide +kernel

theorem step88298 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,9,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step88299 : Forces 17 181 15 [1,3,14,0,12,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step109283 : Forces 17 181 16 [1,3,0,14,12,0,8,0,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109284 : Forces 17 181 16 [1,3,15,14,12,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137873 : Forces 17 181 17 [1,3,0,14,12,15,8,0,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step137874 : Forces 17 181 17 [1,3,16,14,12,15,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161845 : Forces 17 181 18 [1,3,0,14,12,15,8,16,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161846 : Forces 17 181 18 [1,3,17,14,12,15,8,16,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step161847 : Forces 17 181 18 [1,3,0,14,12,15,8,16,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step161848 : Forces 17 181 18 [1,3,0,14,12,15,8,16,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161849 : Forces 17 181 18 [1,3,0,14,12,15,8,16,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step137875 : Forces 17 181 17 [1,3,0,14,12,15,8,16,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161847⟩, True.intro⟩, True.intro⟩, step161848⟩, step161849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137876 : Forces 17 181 17 [1,3,0,14,12,15,8,0,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step137877 : Forces 17 181 17 [1,3,0,14,12,15,8,0,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137878 : Forces 17 181 17 [1,3,0,14,12,15,8,0,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109285 : Forces 17 181 16 [1,3,0,14,12,15,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137875⟩, step137876⟩, True.intro⟩, True.intro⟩, step137877⟩, step137878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137879 : Forces 17 181 17 [1,3,0,14,12,0,8,15,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137880 : Forces 17 181 17 [1,3,16,14,12,0,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161850 : Forces 17 181 18 [1,3,0,14,12,16,8,15,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161851 : Forces 17 181 18 [1,3,17,14,12,16,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step161852 : Forces 17 181 18 [1,3,0,14,12,16,8,15,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step161853 : Forces 17 181 18 [1,3,0,14,12,16,8,15,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step161854 : Forces 17 181 18 [1,3,0,14,12,16,8,15,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step137881 : Forces 17 181 17 [1,3,0,14,12,16,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161852⟩, True.intro⟩, True.intro⟩, step161853⟩, step161854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161855 : Forces 17 181 18 [1,3,0,14,12,0,8,15,16,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step161856 : Forces 17 181 18 [1,3,17,14,12,0,8,15,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step161857 : Forces 17 181 18 [1,3,0,14,12,17,8,15,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step173765 : Forces 17 181 19 [1,3,0,14,12,0,8,15,16,9,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b54549314398834618830c2),(4,p 0x10a0d6106ac6b54548314398834618830c2),(12,p 0x10a0d60e6ac6b544c8314398834518828c2),(8,p 0x2135ac22398a24418820c2),(4,p 0x35ad1e318a1c318818c2),(2,p 0xd6b4318c1c318818c2)] ?_
  decide +kernel

theorem step173766 : Forces 17 181 19 [1,3,18,14,12,0,8,15,16,9,10,17,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step173767 : Forces 17 181 19 [1,3,0,14,12,18,8,15,16,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 52 ?_
  decide +kernel

theorem step173768 : Forces 17 181 19 [1,3,0,14,12,0,8,15,16,9,10,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161858 : Forces 17 181 18 [1,3,0,14,12,0,8,15,16,9,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173766⟩, True.intro⟩, True.intro⟩, step173767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161859 : Forces 17 181 18 [1,3,0,14,12,0,8,15,16,9,10,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step137882 : Forces 17 181 17 [1,3,0,14,12,0,8,15,16,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161856⟩, True.intro⟩, True.intro⟩, step161857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161858⟩, step161859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137883 : Forces 17 181 17 [1,3,0,14,12,0,8,15,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137884 : Forces 17 181 17 [1,3,0,14,12,0,8,15,0,9,10,0,16,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x85062c731464b4a05a4e4c831439882c518828c2),(555,p 0xc98c59525281e318a1c318818c2),(1111,p 0x18c60a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step109286 : Forces 17 181 16 [1,3,0,14,12,0,8,15,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137880⟩, True.intro⟩, True.intro⟩, step137881⟩, True.intro⟩, True.intro⟩, step137882⟩, True.intro⟩, True.intro⟩, step137883⟩, step137884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137885 : Forces 17 181 17 [1,3,0,14,12,0,8,0,15,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137886 : Forces 17 181 17 [1,3,16,14,12,0,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step137887 : Forces 17 181 17 [1,3,0,14,12,16,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step137888 : Forces 17 181 17 [1,3,0,14,12,0,8,16,15,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step137889 : Forces 17 181 17 [1,3,0,14,12,0,8,0,15,9,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step137890 : Forces 17 181 17 [1,3,0,14,12,0,8,0,15,9,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(1905,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step109287 : Forces 17 181 16 [1,3,0,14,12,0,8,0,15,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137886⟩, True.intro⟩, True.intro⟩, step137887⟩, True.intro⟩, step137888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137889⟩, step137890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137891 : Forces 17 181 17 [1,3,0,14,12,0,8,0,0,9,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e549314398834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e548314398834618830c2),(12,p 0x2141ac1cd58d6a8cae520e4c8314398834518828c2),(8,p 0x426b585d5250722398a24418820c2),(4,p 0x6b5a55121071e318a1c318818c2),(2,p 0x6b5a4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step137892 : Forces 17 181 17 [1,3,16,14,12,0,8,0,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step137893 : Forces 17 181 17 [1,3,0,14,12,16,8,0,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step161860 : Forces 17 181 18 [1,3,0,14,12,0,8,16,0,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161861 : Forces 17 181 18 [1,3,17,14,12,0,8,16,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step161862 : Forces 17 181 18 [1,3,0,14,12,17,8,16,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step161863 : Forces 17 181 18 [1,3,0,14,12,0,8,16,17,9,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step161864 : Forces 17 181 18 [1,3,0,14,12,0,8,16,0,9,10,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step137894 : Forces 17 181 17 [1,3,0,14,12,0,8,16,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161861⟩, True.intro⟩, True.intro⟩, step161862⟩, True.intro⟩, True.intro⟩, step161863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137895 : Forces 17 181 17 [1,3,0,14,12,0,8,0,16,9,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137896 : Forces 17 181 17 [1,3,0,14,12,0,8,0,0,9,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e549314398834618830c2),(4,p 0xcae5a0e548314398834618830c2),(12,p 0xcae520e4c8314398834518828c2),(8,p 0x5d5250722398a24418820c2),(4,p 0x55121071e318a1c318818c2),(2,p 0x4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step109288 : Forces 17 181 16 [1,3,0,14,12,0,8,0,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137892⟩, True.intro⟩, True.intro⟩, step137893⟩, True.intro⟩, step137894⟩, step137895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109289 : Forces 17 181 16 [1,3,0,14,12,0,8,0,0,9,10,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step88300 : Forces 17 181 15 [1,3,0,14,12,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109284⟩, True.intro⟩, True.intro⟩, step109285⟩, True.intro⟩, step109286⟩, step109287⟩, True.intro⟩, True.intro⟩, step109288⟩, step109289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88301 : Forces 17 181 15 [1,3,0,0,12,14,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c590628db25a0e2d061482913c718838c2),(476,p 0x759318b2a890838b1c318818c2),(477,p 0x1d318c2a890838b1c318818c2)] ?_
  decide +kernel

theorem step109290 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109291 : Forces 17 181 16 [1,3,15,0,12,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137897 : Forces 17 181 17 [1,3,0,15,12,0,8,14,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137898 : Forces 17 181 17 [1,3,16,15,12,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161865 : Forces 17 181 18 [1,3,0,15,12,16,8,14,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161866 : Forces 17 181 18 [1,3,17,15,12,16,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step161867 : Forces 17 181 18 [1,3,0,15,12,16,8,14,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 36 ?_
  decide +kernel

theorem step161868 : Forces 17 181 18 [1,3,0,15,12,16,8,14,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161869 : Forces 17 181 18 [1,3,0,15,12,16,8,14,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step137899 : Forces 17 181 17 [1,3,0,15,12,16,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161867⟩, True.intro⟩, True.intro⟩, step161868⟩, step161869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161870 : Forces 17 181 18 [1,3,0,15,12,0,8,14,16,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step161871 : Forces 17 181 18 [1,3,17,15,12,0,8,14,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step161872 : Forces 17 181 18 [1,3,0,15,12,17,8,14,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step161873 : Forces 17 181 18 [1,3,0,15,12,0,8,14,16,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161874 : Forces 17 181 18 [1,3,0,15,12,0,8,14,16,9,10,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step137900 : Forces 17 181 17 [1,3,0,15,12,0,8,14,16,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161871⟩, True.intro⟩, True.intro⟩, step161872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161873⟩, step161874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161875 : Forces 17 181 18 [1,3,0,15,12,0,8,14,0,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161876 : Forces 17 181 18 [1,3,17,15,12,0,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173769 : Forces 17 181 19 [1,3,0,15,12,17,8,14,0,9,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step173770 : Forces 17 181 19 [1,3,18,15,12,17,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step173771 : Forces 17 181 19 [1,3,0,15,12,17,8,14,18,9,10,16,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step173772 : Forces 17 181 19 [1,3,0,15,12,17,8,14,0,9,10,16,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step161877 : Forces 17 181 18 [1,3,0,15,12,17,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161878 : Forces 17 181 18 [1,3,0,15,12,0,8,14,17,9,10,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step161879 : Forces 17 181 18 [1,3,0,15,12,0,8,14,0,9,10,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e549314398834618830c2),(4,p 0x64b4a05a4e548314398834618830c2),(12,p 0x64b4a0524e4c8314398834518828c2),(8,p 0x2e5250252722398a24418820c2),(4,p 0x29291e318a1c318818c2),(2,p 0x94a4318c1c318818c2)] ?_
  decide +kernel

theorem step137901 : Forces 17 181 17 [1,3,0,15,12,0,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161876⟩, True.intro⟩, True.intro⟩, step161877⟩, True.intro⟩, True.intro⟩, step161878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137902 : Forces 17 181 17 [1,3,0,15,12,0,8,14,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109292 : Forces 17 181 16 [1,3,0,15,12,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137898⟩, True.intro⟩, True.intro⟩, step137899⟩, True.intro⟩, True.intro⟩, step137900⟩, True.intro⟩, True.intro⟩, step137901⟩, step137902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137903 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step137904 : Forces 17 181 17 [1,3,16,0,12,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161880 : Forces 17 181 18 [1,3,0,16,12,15,8,14,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161881 : Forces 17 181 18 [1,3,17,16,12,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step161882 : Forces 17 181 18 [1,3,0,16,12,15,8,14,17,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1ac48c620630e3c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step161883 : Forces 17 181 18 [1,3,0,16,12,15,8,14,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step161884 : Forces 17 181 18 [1,3,0,16,12,15,8,14,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step137905 : Forces 17 181 17 [1,3,0,16,12,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161882⟩, True.intro⟩, True.intro⟩, step161883⟩, step161884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137906 : Forces 17 181 17 [1,3,0,0,12,15,8,14,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step137907 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step137908 : Forces 17 181 17 [1,3,0,0,12,15,8,14,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109293 : Forces 17 181 16 [1,3,0,0,12,15,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137904⟩, step137905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137906⟩, True.intro⟩, True.intro⟩, step137907⟩, step137908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109294 : Forces 17 181 16 [1,3,0,0,12,0,8,14,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2185062c8314358918c40c61cb9462913c718838c2),(667,p 0x861398b18c50c624990628f2c518828c2),(222,p 0x42d98c58c62888e628b24418820c2),(333,p 0x1b318c0e63091c318818c2)] ?_
  decide +kernel

theorem step137909 : Forces 17 181 17 [1,3,0,0,12,0,8,14,0,9,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step137910 : Forces 17 181 17 [1,3,16,0,12,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161885 : Forces 17 181 18 [1,3,0,16,12,0,8,14,0,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161886 : Forces 17 181 18 [1,3,17,16,12,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step161887 : Forces 17 181 18 [1,3,0,16,12,17,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step161888 : Forces 17 181 18 [1,3,0,16,12,0,8,14,17,9,10,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step161889 : Forces 17 181 18 [1,3,0,16,12,0,8,14,0,9,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step137911 : Forces 17 181 17 [1,3,0,16,12,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161886⟩, True.intro⟩, True.intro⟩, step161887⟩, True.intro⟩, True.intro⟩, step161888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137912 : Forces 17 181 17 [1,3,0,0,12,16,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 10002 [(244,p 0x10a0d6106ac83546cc4a0624e2d261492913c718838c2),(122,p 0x10a0d6106ac835464c4a0624e29261492913c718838c2),(122,p 0x10a0d6106ac835464c4a05a4e29261292913c618830c2),(975,p 0x39ad14948b1c318818c2)] ?_
  decide +kernel

theorem step137913 : Forces 17 181 17 [1,3,0,0,12,0,8,14,16,9,10,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step137914 : Forces 17 181 17 [1,3,0,0,12,0,8,14,0,9,10,15,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109295 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137910⟩, step137911⟩, True.intro⟩, step137912⟩, True.intro⟩, True.intro⟩, step137913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109296 : Forces 17 181 16 [1,3,0,0,12,0,8,14,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c990628f2c518828c2),(1250,p 0x3263165494a078c628b1c318818c2),(833,p 0xc98c58a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step88302 : Forces 17 181 15 [1,3,0,0,12,0,8,14,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109291⟩, step109292⟩, True.intro⟩, step109293⟩, True.intro⟩, True.intro⟩, step109294⟩, True.intro⟩, True.intro⟩, step109295⟩, step109296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109297 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109298 : Forces 17 181 16 [1,3,15,0,12,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137915 : Forces 17 181 17 [1,3,0,15,12,0,8,0,14,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step137916 : Forces 17 181 17 [1,3,16,15,12,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161890 : Forces 17 181 18 [1,3,0,15,12,16,8,0,14,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161891 : Forces 17 181 18 [1,3,17,15,12,16,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step173773 : Forces 17 181 19 [1,3,0,15,12,16,8,17,14,9,10,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step173774 : Forces 17 181 19 [1,3,18,15,12,16,8,17,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step173775 : Forces 17 181 19 [1,3,0,15,12,16,8,17,14,9,10,18,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step173776 : Forces 17 181 19 [1,3,0,15,12,16,8,17,14,9,10,0,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step161892 : Forces 17 181 18 [1,3,0,15,12,16,8,17,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step173773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173775⟩, step173776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161893 : Forces 17 181 18 [1,3,0,15,12,16,8,0,14,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161894 : Forces 17 181 18 [1,3,0,15,12,16,8,0,14,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step137917 : Forces 17 181 17 [1,3,0,15,12,16,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161893⟩, step161894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161895 : Forces 17 181 18 [1,3,0,15,12,0,8,16,14,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step161896 : Forces 17 181 18 [1,3,17,15,12,0,8,16,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 47 ?_
  decide +kernel

theorem step173777 : Forces 17 181 19 [1,3,0,15,12,17,8,16,14,9,10,0,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step173778 : Forces 17 181 19 [1,3,18,15,12,17,8,16,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step173779 : Forces 17 181 19 [1,3,0,15,12,17,8,16,14,9,10,18,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step173780 : Forces 17 181 19 [1,3,0,15,12,17,8,16,14,9,10,0,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step161897 : Forces 17 181 18 [1,3,0,15,12,17,8,16,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step173777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173779⟩, step173780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161898 : Forces 17 181 18 [1,3,0,15,12,0,8,16,14,9,10,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step161899 : Forces 17 181 18 [1,3,0,15,12,0,8,16,14,9,10,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step137918 : Forces 17 181 17 [1,3,0,15,12,0,8,16,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161896⟩, True.intro⟩, True.intro⟩, step161897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161898⟩, step161899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161900 : Forces 17 181 18 [1,3,0,15,12,0,8,0,14,9,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161901 : Forces 17 181 18 [1,3,17,15,12,0,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173781 : Forces 17 181 19 [1,3,0,15,12,17,8,0,14,9,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173782 : Forces 17 181 19 [1,3,18,15,12,17,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 49 ?_
  decide +kernel

theorem step173783 : Forces 17 181 19 [1,3,0,15,12,17,8,18,14,9,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173784 : Forces 17 181 19 [1,3,0,15,12,17,8,0,14,9,10,16,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step161902 : Forces 17 181 18 [1,3,0,15,12,17,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161903 : Forces 17 181 18 [1,3,0,15,12,0,8,17,14,9,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step161904 : Forces 17 181 18 [1,3,0,15,12,0,8,0,14,9,10,16,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step137919 : Forces 17 181 17 [1,3,0,15,12,0,8,0,14,9,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161901⟩, True.intro⟩, True.intro⟩, step161902⟩, True.intro⟩, step161903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137920 : Forces 17 181 17 [1,3,0,15,12,0,8,0,14,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109299 : Forces 17 181 16 [1,3,0,15,12,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137916⟩, True.intro⟩, True.intro⟩, step137917⟩, True.intro⟩, step137918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137919⟩, step137920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109300 : Forces 17 181 16 [1,3,0,0,12,15,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step109301 : Forces 17 181 16 [1,3,0,0,12,0,8,15,14,9,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step137921 : Forces 17 181 17 [1,3,0,0,12,0,8,0,14,9,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step137922 : Forces 17 181 17 [1,3,16,0,12,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161905 : Forces 17 181 18 [1,3,0,16,12,0,8,0,14,9,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step161906 : Forces 17 181 18 [1,3,17,16,12,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 48 ?_
  decide +kernel

theorem step161907 : Forces 17 181 18 [1,3,0,16,12,17,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step161908 : Forces 17 181 18 [1,3,0,16,12,0,8,17,14,9,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step161909 : Forces 17 181 18 [1,3,0,16,12,0,8,0,14,9,10,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step137923 : Forces 17 181 17 [1,3,0,16,12,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step161905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161906⟩, True.intro⟩, True.intro⟩, step161907⟩, True.intro⟩, step161908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137924 : Forces 17 181 17 [1,3,0,0,12,16,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(488,p 0x10a0d6106ac83543da932620e2d061482913c718838c2),(732,p 0x35ad1084091c318818c2),(487,p 0x21081218c6)] ?_
  decide +kernel

theorem step137925 : Forces 17 181 17 [1,3,0,0,12,0,8,16,14,9,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(219,p 0x42835841ab20d50e6a4b9462913c718838c2),(382,p 0x2141ac20d58d6a8990628f2c518828c2),(1093,p 0x35ad0e63091c318818c2)] ?_
  decide +kernel

theorem step137926 : Forces 17 181 17 [1,3,0,0,12,0,8,0,14,9,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step109302 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,9,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step137921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137922⟩, step137923⟩, True.intro⟩, step137924⟩, True.intro⟩, step137925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109303 : Forces 17 181 16 [1,3,0,0,12,0,8,0,14,9,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88303 : Forces 17 181 15 [1,3,0,0,12,0,8,0,14,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109298⟩, step109299⟩, True.intro⟩, step109300⟩, True.intro⟩, step109301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109302⟩, step109303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88304 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,9,10,14,0,6,5,2] [] Required := by
  refine priced 9997 [(217,p 0x42835841ab20d51b64c41ca9262913c718838c2),(435,p 0x42835841ab1cd5195cb41c990628f34518828c2),(218,p 0x6b5a55121070e63091c318818c2),(217,p 0x1321080c63091c318818c2),(1087,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step88305 : Forces 17 181 15 [1,3,0,0,12,0,8,0,0,9,10,0,14,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x21418b1cc5195cb41c990628f2c518828c2),(1250,p 0xc98c5954c841c78c628b1c318818c2),(833,p 0xc98c59544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71416 : Forces 17 181 14 [1,3,0,0,12,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88299⟩, step88300⟩, True.intro⟩, step88301⟩, True.intro⟩, step88302⟩, step88303⟩, True.intro⟩, True.intro⟩, step88304⟩, step88305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52724 : Forces 17 181 13 [1,3,0,0,12,0,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71416
  decide +kernel

theorem step52725 : Forces 17 181 13 [1,3,0,0,0,12,8,0,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(185,p 0x861418b20c51b64c41c5a0c5513c718838c2),(185,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(556,p 0x85d318b18c51754941c420c3cd24418820c2),(370,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step88306 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,9,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88307 : Forces 17 181 15 [1,3,14,0,0,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(10000,p 0x18c6094a46962108)] ?_
  decide +kernel

theorem step109304 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step109305 : Forces 17 181 16 [1,3,15,14,0,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137927 : Forces 17 181 17 [1,3,0,14,15,0,8,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137928 : Forces 17 181 17 [1,3,16,14,15,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161910 : Forces 17 181 18 [1,3,0,14,15,16,8,12,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161911 : Forces 17 181 18 [1,3,17,14,15,16,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step161912 : Forces 17 181 18 [1,3,0,14,15,16,8,12,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step161913 : Forces 17 181 18 [1,3,0,14,15,16,8,12,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step161914 : Forces 17 181 18 [1,3,0,14,15,16,8,12,0,9,10,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step137929 : Forces 17 181 17 [1,3,0,14,15,16,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161912⟩, True.intro⟩, True.intro⟩, step161913⟩, step161914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137930 : Forces 17 181 17 [1,3,0,14,15,0,8,12,16,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step137931 : Forces 17 181 17 [1,3,0,14,15,0,8,12,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(769,p 0x1ad6894a4318c1c318818c2),(770,p 0x12948631818c6)] ?_
  decide +kernel

theorem step137932 : Forces 17 181 17 [1,3,0,14,15,0,8,12,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109306 : Forces 17 181 16 [1,3,0,14,15,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137928⟩, True.intro⟩, True.intro⟩, step137929⟩, True.intro⟩, True.intro⟩, step137930⟩, True.intro⟩, True.intro⟩, step137931⟩, step137932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137933 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step137934 : Forces 17 181 17 [1,3,16,14,0,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161915 : Forces 17 181 18 [1,3,0,14,16,15,8,12,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161916 : Forces 17 181 18 [1,3,17,14,16,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step161917 : Forces 17 181 18 [1,3,0,14,16,15,8,12,17,9,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1ac48c620630e3c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step161918 : Forces 17 181 18 [1,3,0,14,16,15,8,12,0,9,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d519312818938b4984a4a3c618830c2),(858,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step161919 : Forces 17 181 18 [1,3,0,14,16,15,8,12,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137935 : Forces 17 181 17 [1,3,0,14,16,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161917⟩, True.intro⟩, True.intro⟩, step161918⟩, step161919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137936 : Forces 17 181 17 [1,3,0,14,0,15,8,12,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step137937 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step137938 : Forces 17 181 17 [1,3,0,14,0,15,8,12,0,9,10,0,16,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c12948529418c6)] ?_
  decide +kernel

theorem step109307 : Forces 17 181 16 [1,3,0,14,0,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137934⟩, True.intro⟩, step137935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137936⟩, True.intro⟩, True.intro⟩, step137937⟩, step137938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109308 : Forces 17 181 16 [1,3,0,14,0,0,8,12,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x861398b1ac50c6249a239482c518828c2),(953,p 0x42d98c58c62889e294824418820c2),(952,p 0x318c1a294a)] ?_
  decide +kernel

theorem step109309 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x2141ac20d58e6a8c96940b49c9a2394834518828c2),(344,p 0x6b5a25291e294a1c318818c2),(2069,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step109310 : Forces 17 181 16 [1,3,0,14,0,0,8,12,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c9a239482c518828c2),(625,p 0xd98c58c628b94940949c89e294824418820c2),(833,p 0xc98c58a4a479629481c318818c2),(1458,p 0x1a294a)] ?_
  decide +kernel

theorem step88308 : Forces 17 181 15 [1,3,0,14,0,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109305⟩, True.intro⟩, step109306⟩, step109307⟩, True.intro⟩, True.intro⟩, step109308⟩, True.intro⟩, True.intro⟩, step109309⟩, step109310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109311 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,9,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step109312 : Forces 17 181 16 [1,3,15,0,14,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step137939 : Forces 17 181 17 [1,3,0,15,14,0,8,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step137940 : Forces 17 181 17 [1,3,16,15,14,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161920 : Forces 17 181 18 [1,3,0,15,14,16,8,12,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161921 : Forces 17 181 18 [1,3,17,15,14,16,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step161922 : Forces 17 181 18 [1,3,0,15,14,16,8,12,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step161923 : Forces 17 181 18 [1,3,0,15,14,16,8,12,0,9,10,17,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step161924 : Forces 17 181 18 [1,3,0,15,14,16,8,12,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step137941 : Forces 17 181 17 [1,3,0,15,14,16,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161922⟩, True.intro⟩, True.intro⟩, step161923⟩, step161924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137942 : Forces 17 181 17 [1,3,0,15,14,0,8,12,16,9,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x4309cc58d62863124c831439882c518828c2),(953,p 0x10b66316318a22398a24418820c2),(952,p 0xc630318c)] ?_
  decide +kernel

theorem step137943 : Forces 17 181 17 [1,3,0,15,14,0,8,12,0,9,10,16,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d60f6ac6b5464b4a05a4e4c831439882c518828c2),(769,p 0x1ad6894a4318c1c318818c2),(770,p 0x12948631818c6)] ?_
  decide +kernel

theorem step137944 : Forces 17 181 17 [1,3,0,15,14,0,8,12,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step109313 : Forces 17 181 16 [1,3,0,15,14,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137940⟩, True.intro⟩, True.intro⟩, step137941⟩, True.intro⟩, True.intro⟩, step137942⟩, True.intro⟩, True.intro⟩, step137943⟩, step137944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137945 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,9,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step137946 : Forces 17 181 17 [1,3,16,0,14,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step161925 : Forces 17 181 18 [1,3,0,16,14,15,8,12,0,9,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step161926 : Forces 17 181 18 [1,3,17,16,14,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step161927 : Forces 17 181 18 [1,3,0,16,14,15,8,12,17,9,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step161928 : Forces 17 181 18 [1,3,0,16,14,15,8,12,0,9,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d519312818938b4984a4a3c618830c2),(858,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step161929 : Forces 17 181 18 [1,3,0,16,14,15,8,12,0,9,10,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step137947 : Forces 17 181 17 [1,3,0,16,14,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161927⟩, True.intro⟩, True.intro⟩, step161928⟩, step161929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137948 : Forces 17 181 17 [1,3,0,0,14,15,8,12,16,9,10,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 35 ?_
  decide +kernel

theorem step137949 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,9,10,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step137950 : Forces 17 181 17 [1,3,0,0,14,15,8,12,0,9,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109314 : Forces 17 181 16 [1,3,0,0,14,15,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step137945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137946⟩, step137947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137948⟩, True.intro⟩, True.intro⟩, step137949⟩, step137950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109315 : Forces 17 181 16 [1,3,0,0,14,0,8,12,15,9,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2185062c8314358918c40c61cb9462913c718838c2),(667,p 0x861398b18c50c624990628f2c518828c2),(222,p 0x42d98c58c62888e628b24418820c2),(333,p 0x1b318c0e63091c318818c2)] ?_
  decide +kernel

theorem step109316 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,9,10,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x2141ac1ed58d6a8c96940b49c990628f2c518828c2),(769,p 0x6b5a25290e63091c318818c2),(770,p 0x4a5218c61218c6),(769,p 0x63182108)] ?_
  decide +kernel

theorem step109317 : Forces 17 181 16 [1,3,0,0,14,0,8,12,0,9,10,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e628c96940b49c990628f2c518828c2),(1250,p 0x3263165494a078c628b1c318818c2),(833,p 0xc98c58a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step88309 : Forces 17 181 15 [1,3,0,0,14,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109312⟩, step109313⟩, True.intro⟩, step109314⟩, True.intro⟩, True.intro⟩, step109315⟩, True.intro⟩, True.intro⟩, step109316⟩, step109317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88310 : Forces 17 181 15 [1,3,0,0,0,14,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58f628c98940b49c524c4d134618830c2),(476,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(477,p 0x6cc6304a522c91c318818c2),(476,p 0x162108)] ?_
  decide +kernel

theorem step88311 : Forces 17 181 15 [1,3,0,0,0,0,8,12,14,9,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2185062c6b14318918c41544f2c518828c2),(4,p 0x85b318b18c5113cb24418820c2),(3,p 0xc6306962108)] ?_
  decide +kernel

theorem step88312 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,9,10,14,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x42835841ab1cd519312816939545134518828c2),(2,p 0x4283583dab1ad5192d2814939344f2c518828c2),(2,p 0x35ad12948f2c91c318818c2),(5,p 0x25291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step88313 : Forces 17 181 15 [1,3,0,0,0,0,8,12,0,9,10,0,14,6,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step71417 : Forces 17 181 14 [1,3,0,0,0,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88307⟩, step88308⟩, step88309⟩, step88310⟩, True.intro⟩, True.intro⟩, step88311⟩, True.intro⟩, True.intro⟩, step88312⟩, step88313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52726 : Forces 17 181 13 [1,3,0,0,0,0,8,12,0,9,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71417
  decide +kernel

end Pure17L181
