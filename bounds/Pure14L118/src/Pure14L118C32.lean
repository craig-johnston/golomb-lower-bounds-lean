import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2449 : Forces 14 118 8 [1,2,0,0,0,0,0,0,0,0,6,5,4] [7] Required := by
  refine priced 58 [(4,p 0x1b6d755344f34518828c2),(2,p 0x1b5554d13cd24418820c2),(2,p 0x154d344f3491c318818c2)] ?_
  decide +kernel

theorem step2450 : Forces 14 118 8 [1,2,7,0,0,0,0,0,0,0,6,5,4] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step2451 : Forces 14 118 8 [1,2,0,7,0,0,0,0,0,0,6,5,4] [] Required := by
  refine priced 10001 [(667,p 0xdb6ba69a239482c518828c2),(666,p 0xdaa9a689a314824418820c2),(667,p 0x9a279a294a)] ?_
  decide +kernel

theorem step2452 : Forces 14 118 8 [1,2,0,0,7,0,0,0,0,0,6,5,4] [] Required := by
  refine priced 9999 [(833,p 0xdb6ba6990628f2c518828c2),(834,p 0xba69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step5829 : Forces 14 118 9 [1,2,0,0,0,7,0,0,0,0,6,5,4] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5830 : Forces 14 118 9 [1,2,8,0,0,7,0,0,0,0,6,5,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step5831 : Forces 14 118 9 [1,2,0,8,0,7,0,0,0,0,6,5,4] [] Required := by
  refine priced 10003 [(417,p 0x6db65524e622414834618830c2),(833,p 0x6d74d320e61e314824418820c2),(417,p 0x9a239ce),(416,p 0x264210)] ?_
  decide +kernel

theorem step5832 : Forces 14 118 9 [1,2,0,0,8,7,0,0,0,0,6,5,4] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step5833 : Forces 14 118 9 [1,2,0,0,0,7,8,0,0,0,6,5,4] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step5834 : Forces 14 118 9 [1,2,0,0,0,7,0,8,0,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x6d729282641cc3cd24418820c2),(1,p 0x5d325282239cc34b1c318818c2),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step23339 : Forces 14 118 11 [1,2,0,0,0,7,0,0,8,0,6,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23340 : Forces 14 118 11 [1,2,10,0,0,7,0,0,8,0,6,5,4] [] Required := by
  refine priced 10001 [(1667,p 0x2e52924d11ce61a58841842082102),(1666,p 0x2a52924cf1ce61a2108),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step23341 : Forces 14 118 11 [1,2,0,10,0,7,0,0,8,0,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x365a924d320e61e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step23342 : Forces 14 118 11 [1,2,0,0,10,7,0,0,8,0,6,5,4] [] Required := by
  refine priced 10003 [(667,p 0x366a925d324e610728f2c518828c2),(666,p 0x1729492688e730b1c318818c2),(667,p 0x2d4a2678e730b1c318818c2),(667,p 0x44739c2108)] ?_
  decide +kernel

theorem step23343 : Forces 14 118 11 [1,2,0,0,0,7,10,0,8,0,6,5,4] [] Required := by
  refine priced 10002 [(238,p 0x36629254941c4a0c3cd24418820c2),(1191,p 0x365a924c941c420c3cd24418820c2),(476,p 0x2d4a26420e3491c318818c2),(952,p 0x2108162108)] ?_
  decide +kernel

theorem step23344 : Forces 14 118 11 [1,2,0,0,0,7,0,10,8,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x36629229482649cc3cd24418820c2),(1,p 0x294a1e39cc3491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step23345 : Forces 14 118 11 [1,2,0,0,0,7,0,0,8,10,6,5,4] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12484 : Forces 14 118 10 [1,2,0,0,0,7,0,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step23339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23340⟩, step23341⟩, step23342⟩, True.intro⟩, step23343⟩, step23344⟩, True.intro⟩, step23345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5835 : Forces 14 118 9 [1,2,0,0,0,7,0,0,8,0,6,5,4] [] Required := by
  refine advance 11 13 ?_ step12484
  decide +kernel

theorem step5836 : Forces 14 118 9 [1,2,0,0,0,7,0,0,0,8,6,5,4] [] Required := by
  refine priced 58 [(4,p 0x36baa49cc44f34518828c2),(2,p 0x2aaa641cc3cd24418820c2),(2,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2453 : Forces 14 118 8 [1,2,0,0,0,7,0,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step5829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5830⟩, step5831⟩, step5832⟩, True.intro⟩, step5833⟩, step5834⟩, step5835⟩, step5836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5837 : Forces 14 118 9 [1,2,0,0,0,0,7,0,0,0,6,5,4] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step5838 : Forces 14 118 9 [1,2,8,0,0,0,7,0,0,0,6,5,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step5839 : Forces 14 118 9 [1,2,0,8,0,0,7,0,0,0,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x6d74c941c89e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step5840 : Forces 14 118 9 [1,2,0,0,8,0,7,0,0,0,6,5,4] [] Required := by
  refine priced 10000 [(417,p 0x6db5ca41c990628f2c518828c2),(416,p 0x6db54941c990628f2c518828c2),(834,p 0x5d34c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5841 : Forces 14 118 9 [1,2,0,0,0,8,7,0,0,0,6,5,4] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step5842 : Forces 14 118 9 [1,2,0,0,0,0,7,8,0,0,6,5,4] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step23346 : Forces 14 118 11 [1,2,0,0,0,0,7,0,8,0,6,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step23347 : Forces 14 118 11 [1,2,10,0,0,0,7,0,8,0,6,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step23348 : Forces 14 118 11 [1,2,0,10,0,0,7,0,8,0,6,5,4] [] Required := by
  refine priced 10000 [(208,p 0x366a925ca41c9a239482c518828c2),(417,p 0x366a9254941c9a239482c518828c2),(625,p 0x365a924c941c89e294824418820c2),(208,p 0x52944c841c79629481c318818c2),(834,p 0x21081a294a)] ?_
  decide +kernel

theorem step82914 : Forces 14 118 13 [1,2,0,0,10,0,7,0,8,0,6,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step82915 : Forces 14 118 13 [1,2,12,0,10,0,7,0,8,0,6,5,4] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130948 : Forces 14 118 14 [1,2,0,12,10,0,7,0,8,0,6,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130949 : Forces 14 118 14 [1,2,13,12,10,0,7,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step130950 : Forces 14 118 14 [1,2,0,12,10,13,7,0,8,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step159725 : Forces 14 118 15 [1,2,0,12,10,0,7,13,8,0,6,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step159726 : Forces 14 118 15 [1,2,14,12,10,0,7,13,8,0,6,5,4] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step159727 : Forces 14 118 15 [1,2,0,12,10,14,7,13,8,0,6,5,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step159728 : Forces 14 118 15 [1,2,0,12,10,0,7,13,8,14,6,5,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step130951 : Forces 14 118 14 [1,2,0,12,10,0,7,13,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step159725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159726⟩, True.intro⟩, True.intro⟩, step159727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130952 : Forces 14 118 14 [1,2,0,12,10,0,7,0,8,13,6,5,4] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step82916 : Forces 14 118 13 [1,2,0,12,10,0,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step130948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130949⟩, True.intro⟩, True.intro⟩, step130950⟩, True.intro⟩, step130951⟩, True.intro⟩, step130952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130953 : Forces 14 118 14 [1,2,0,0,10,12,7,0,8,0,6,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130954 : Forces 14 118 14 [1,2,13,0,10,12,7,0,8,0,6,5,4] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step159729 : Forces 14 118 15 [1,2,0,13,10,12,7,0,8,0,6,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159730 : Forces 14 118 15 [1,2,14,13,10,12,7,0,8,0,6,5,4] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step159731 : Forces 14 118 15 [1,2,0,13,10,12,7,14,8,0,6,5,4] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step159732 : Forces 14 118 15 [1,2,0,13,10,12,7,0,8,14,6,5,4] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step130955 : Forces 14 118 14 [1,2,0,13,10,12,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step159729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159731⟩, True.intro⟩, step159732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130956 : Forces 14 118 14 [1,2,0,0,10,12,7,13,8,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step130957 : Forces 14 118 14 [1,2,0,0,10,12,7,0,8,13,6,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step82917 : Forces 14 118 13 [1,2,0,0,10,12,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step130953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130954⟩, step130955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130956⟩, True.intro⟩, step130957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82918 : Forces 14 118 13 [1,2,0,0,10,0,7,12,8,0,6,5,4] [] Required := by
  refine priced 10003 [(667,p 0x1b354916a40a51c990628f2c518828c2),(1333,p 0xb52878c628b1c318818c2)] ?_
  decide +kernel

theorem step82919 : Forces 14 118 13 [1,2,0,0,10,0,7,0,8,12,6,5,4] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step43962 : Forces 14 118 12 [1,2,0,0,10,0,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step82914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82915⟩, step82916⟩, True.intro⟩, step82917⟩, True.intro⟩, step82918⟩, True.intro⟩, step82919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23349 : Forces 14 118 11 [1,2,0,0,10,0,7,0,8,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step43962
  decide +kernel

theorem step23350 : Forces 14 118 11 [1,2,0,0,0,10,7,0,8,0,6,5,4] [] Required := by
  refine priced 10002 [(238,p 0x36629254941c4a0c3cd24418820c2),(1191,p 0x365a924c941c420c3cd24418820c2),(476,p 0x2d4a26420e3491c318818c2),(952,p 0x2108162108)] ?_
  decide +kernel

theorem step23351 : Forces 14 118 11 [1,2,0,0,0,0,7,10,8,0,6,5,4] [] Required := by
  refine priced 9999 [(476,p 0x366a92354816a3934cf2c518828c2),(238,p 0x1b314914a4133cd24418820c2),(1429,p 0x14a50d2c91c318818c2),(2143,p 0x6962108),(238,p 0x2108)] ?_
  decide +kernel

theorem step23352 : Forces 14 118 11 [1,2,0,0,0,0,7,0,8,10,6,5,4] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step12485 : Forces 14 118 10 [1,2,0,0,0,0,7,0,8,0,6,5,4] [] Required := by
  refine splitGap ?_ step23346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23347⟩, step23348⟩, step23349⟩, step23350⟩, True.intro⟩, step23351⟩, True.intro⟩, step23352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5843 : Forces 14 118 9 [1,2,0,0,0,0,7,0,8,0,6,5,4] [] Required := by
  refine advance 11 13 ?_ step12485
  decide +kernel

theorem step5844 : Forces 14 118 9 [1,2,0,0,0,0,7,0,0,8,6,5,4] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f34518828c2),(2,p 0x2aa9283913cd24418820c2),(2,p 0x26990838f3491c318818c2)] ?_
  decide +kernel

theorem step2454 : Forces 14 118 8 [1,2,0,0,0,0,7,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step5837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5838⟩, step5839⟩, step5840⟩, step5841⟩, True.intro⟩, step5842⟩, step5843⟩, step5844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5845 : Forces 14 118 9 [1,2,0,0,0,0,0,7,0,0,6,5,4] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5055344f34518828c2),(2,p 0xdaa52504d13cd24418820c2),(2,p 0xaa64a5044f3491c318818c2)] ?_
  decide +kernel

theorem step5846 : Forces 14 118 9 [1,2,8,0,0,0,0,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step23353 : Forces 14 118 11 [1,2,0,8,0,0,0,7,0,0,6,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step23354 : Forces 14 118 11 [1,2,10,8,0,0,0,7,0,0,6,5,4] [] Required := by
  refine priced 10002 [(517,p 0x36d9694154d11ca40c51852882942),(62,p 0x36b9494134511ca40a51852882942),(27,p 0x36b94941344f18a40a51852882942),(418,p 0x6d729282689e3148),(27,p 0x6d725282679e3148),(10,p 0x65325282279a3148),(99,p 0x5d325282279a2948),(275,p 0x154c94a089e314a),(89,p 0x154c94a089a314a),(10,p 0x5494a489a294a),(179,p 0x94a479a294a)] ?_
  decide +kernel

theorem step23355 : Forces 14 118 11 [1,2,0,8,10,0,0,7,0,0,6,5,4] [] Required := by
  refine priced 10000 [(556,p 0x36d96941344831439882c518828c2),(555,p 0x36c94941344831439882c518828c2),(1111,p 0x25291e318c)] ?_
  decide +kernel

theorem step23356 : Forces 14 118 11 [1,2,0,8,0,10,0,7,0,0,6,5,4] [] Required := by
  refine priced 10002 [(833,p 0x36b94941320e61e314824418820c2),(834,p 0x36a92941320e61a314824418820c2),(833,p 0x12948739c294a),(833,p 0x94a4294a),(834,p 0x294a)] ?_
  decide +kernel

theorem step23357 : Forces 14 118 11 [1,2,0,8,0,0,10,7,0,0,6,5,4] [] Required := by
  refine priced 10002 [(833,p 0x36b94940949c89e314824418820c2),(834,p 0x36a92940949c89a294824418820c2),(1666,p 0x25291a294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step23358 : Forces 14 118 11 [1,2,0,8,0,0,0,7,10,0,6,5,4] [] Required := by
  refine priced 10000 [(667,p 0x36629229482699e31482c518828c2),(666,p 0x365a9229482689a314824418820c2),(2000,p 0x79a294a)] ?_
  decide +kernel

theorem step23359 : Forces 14 118 11 [1,2,0,8,0,0,0,7,0,10,6,5,4] [] Required := by
  refine priced 10003 [(179,p 0x1b35282aaa2414834618830c2),(357,p 0x1b2d282a9a239482c518828c2),(178,p 0x1529282689e31482c518820c2),(536,p 0x1529282689e314824418820c2)] ?_
  decide +kernel

theorem step12486 : Forces 14 118 10 [1,2,0,8,0,0,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step23353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23354⟩, True.intro⟩, step23355⟩, step23356⟩, step23357⟩, True.intro⟩, step23358⟩, step23359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5847 : Forces 14 118 9 [1,2,0,8,0,0,0,7,0,0,6,5,4] [] Required := by
  refine advance 11 13 ?_ step12486
  decide +kernel

theorem step5848 : Forces 14 118 9 [1,2,0,0,8,0,0,7,0,0,6,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6db2d2826990628f2c518828c2),(834,p 0x5d325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step5849 : Forces 14 118 9 [1,2,0,0,0,8,0,7,0,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x6d729282641cc3cd24418820c2),(1,p 0x5d325282239cc34b1c318818c2),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step5850 : Forces 14 118 9 [1,2,0,0,0,0,8,7,0,0,6,5,4] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step5851 : Forces 14 118 9 [1,2,0,0,0,0,0,7,8,0,6,5,4] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step5852 : Forces 14 118 9 [1,2,0,0,0,0,0,7,0,8,6,5,4] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2455 : Forces 14 118 8 [1,2,0,0,0,0,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step5845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5846⟩, step5847⟩, step5848⟩, step5849⟩, step5850⟩, True.intro⟩, step5851⟩, step5852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5853 : Forces 14 118 9 [1,2,0,0,0,0,0,0,7,0,6,5,4] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step5854 : Forces 14 118 9 [1,2,8,0,0,0,0,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step5855 : Forces 14 118 9 [1,2,0,8,0,0,0,0,7,0,6,5,4] [] Required := by
  refine priced 9997 [(714,p 0x6cd524ba69a239482c518828c2),(238,p 0x6cd524aa699e39482c518828c2),(238,p 0x5ca5249a679a294824418820c2),(715,p 0x89e318c),(238,p 0x8420318c)] ?_
  decide +kernel

theorem step5856 : Forces 14 118 9 [1,2,0,0,8,0,0,0,7,0,6,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd524ba6990628f2c518828c2),(417,p 0x5ca5249a278c628b1c318818c2),(417,p 0xa5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23360 : Forces 14 118 11 [1,2,0,0,0,8,0,0,7,0,6,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23361 : Forces 14 118 11 [1,2,10,0,0,8,0,0,7,0,6,5,4] [] Required := by
  refine priced 10001 [(1667,p 0x2e52924d11ce61a58841842082102),(1666,p 0x2a52924cf1ce61a2108),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step23362 : Forces 14 118 11 [1,2,0,10,0,8,0,0,7,0,6,5,4] [] Required := by
  refine priced 9997 [(588,p 0x366a925d324e61e39482c518828c2),(588,p 0x3662924d320e61e314824418820c2),(1177,p 0x88e738529418c6),(588,p 0x44739c294a),(588,p 0x4210)] ?_
  decide +kernel

theorem step23363 : Forces 14 118 11 [1,2,0,0,10,8,0,0,7,0,6,5,4] [] Required := by
  refine priced 10003 [(667,p 0x366a925d324e610728f2c518828c2),(666,p 0x1729492688e730b1c318818c2),(667,p 0x2d4a2678e730b1c318818c2),(667,p 0x44739c2108)] ?_
  decide +kernel

theorem step23364 : Forces 14 118 11 [1,2,0,0,0,8,10,0,7,0,6,5,4] [] Required := by
  refine priced 10000 [(256,p 0x36629254941c4a0c3cd24418820c2),(1026,p 0x3662924c941c420c3cd24418820c2),(769,p 0xa5284a103491c318818c2),(1539,p 0x2108162108),(513,p 0x294a)] ?_
  decide +kernel

theorem step23365 : Forces 14 118 11 [1,2,0,0,0,8,0,10,7,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x36629229482649cc3cd24418820c2),(1,p 0xa52839ce3491c318818c2),(1,p 0x1ce7162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step23366 : Forces 14 118 11 [1,2,0,0,0,8,0,0,7,10,6,5,4] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12487 : Forces 14 118 10 [1,2,0,0,0,8,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step23360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23361⟩, step23362⟩, step23363⟩, True.intro⟩, step23364⟩, step23365⟩, True.intro⟩, step23366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5857 : Forces 14 118 9 [1,2,0,0,0,8,0,0,7,0,6,5,4] [] Required := by
  refine advance 11 13 ?_ step12487
  decide +kernel

theorem step23367 : Forces 14 118 11 [1,2,0,0,0,0,8,0,7,0,6,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step23368 : Forces 14 118 11 [1,2,10,0,0,0,8,0,7,0,6,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step23369 : Forces 14 118 11 [1,2,0,10,0,0,8,0,7,0,6,5,4] [] Required := by
  refine priced 10002 [(417,p 0x366a925ca41c9a239482c518828c2),(139,p 0x366a9254941c9a239482c518828c2),(555,p 0x365a924c941c89e314824418820c2),(278,p 0x2e52924c941c79a294824418820c2),(833,p 0x21081a294a)] ?_
  decide +kernel

theorem step82920 : Forces 14 118 13 [1,2,0,0,10,0,8,0,7,0,6,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step82921 : Forces 14 118 13 [1,2,12,0,10,0,8,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step82922 : Forces 14 118 13 [1,2,0,12,10,0,8,0,7,0,6,5,4] [] Required := by
  refine priced 9999 [(952,p 0x1b35492e4a0e4c831439882c518828c2),(477,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130958 : Forces 14 118 14 [1,2,0,0,10,12,8,0,7,0,6,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130959 : Forces 14 118 14 [1,2,13,0,10,12,8,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step159733 : Forces 14 118 15 [1,2,0,13,10,12,8,0,7,0,6,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159734 : Forces 14 118 15 [1,2,14,13,10,12,8,0,7,0,6,5,4] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step159735 : Forces 14 118 15 [1,2,0,13,10,12,8,14,7,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step159736 : Forces 14 118 15 [1,2,0,13,10,12,8,0,7,14,6,5,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step130960 : Forces 14 118 14 [1,2,0,13,10,12,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step159733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159735⟩, True.intro⟩, step159736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130961 : Forces 14 118 14 [1,2,0,0,10,12,8,13,7,0,6,5,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step130962 : Forces 14 118 14 [1,2,0,0,10,12,8,0,7,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step82923 : Forces 14 118 13 [1,2,0,0,10,12,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step130958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130959⟩, step130960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130961⟩, True.intro⟩, step130962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82924 : Forces 14 118 13 [1,2,0,0,10,0,8,12,7,0,6,5,4] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step82925 : Forces 14 118 13 [1,2,0,0,10,0,8,0,7,12,6,5,4] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step43963 : Forces 14 118 12 [1,2,0,0,10,0,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step82920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82921⟩, step82922⟩, True.intro⟩, step82923⟩, True.intro⟩, step82924⟩, True.intro⟩, step82925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23370 : Forces 14 118 11 [1,2,0,0,10,0,8,0,7,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step43963
  decide +kernel

theorem step23371 : Forces 14 118 11 [1,2,0,0,0,10,8,0,7,0,6,5,4] [] Required := by
  refine priced 10000 [(256,p 0x36629254941c4a0c3cd24418820c2),(1026,p 0x3662924c941c420c3cd24418820c2),(769,p 0xa5284a103491c318818c2),(1539,p 0x2108162108),(513,p 0x294a)] ?_
  decide +kernel

theorem step23372 : Forces 14 118 11 [1,2,0,0,0,0,8,10,7,0,6,5,4] [] Required := by
  refine priced 9999 [(476,p 0x366a92354816a3934cf2c518828c2),(238,p 0x1b314914a4133cd24418820c2),(1429,p 0x14a50d2c91c318818c2),(2143,p 0x6962108),(238,p 0x2108)] ?_
  decide +kernel

theorem step23373 : Forces 14 118 11 [1,2,0,0,0,0,8,0,7,10,6,5,4] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step12488 : Forces 14 118 10 [1,2,0,0,0,0,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step23367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23368⟩, step23369⟩, step23370⟩, step23371⟩, True.intro⟩, step23372⟩, True.intro⟩, step23373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5858 : Forces 14 118 9 [1,2,0,0,0,0,8,0,7,0,6,5,4] [] Required := by
  refine advance 11 13 ?_ step12488
  decide +kernel

theorem step5859 : Forces 14 118 9 [1,2,0,0,0,0,0,8,7,0,6,5,4] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step5860 : Forces 14 118 9 [1,2,0,0,0,0,0,0,7,8,6,5,4] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step2456 : Forces 14 118 8 [1,2,0,0,0,0,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step5853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5854⟩, step5855⟩, step5856⟩, step5857⟩, step5858⟩, step5859⟩, True.intro⟩, step5860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2457 : Forces 14 118 8 [1,2,0,0,0,0,0,0,0,7,6,5,4] [] Required := by
  refine priced 58 [(4,p 0x6d755344f34518828c2),(2,p 0x5554d13cd24418820c2),(2,p 0x4d344f3491c318818c2)] ?_
  decide +kernel

theorem step1292 : Forces 14 118 7 [1,2,0,0,0,0,0,0,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step2449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2450⟩, step2451⟩, step2452⟩, step2453⟩, step2454⟩, step2455⟩, step2456⟩, step2457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11 : Forces 14 118 3 [1,0,2,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(30,p 0x6db6db6db5554cf1c831a3082),(31,p 0x6db6db6d75554cf1c831a3082),(427,p 0x6db6db6d555344d1883162882),(183,p 0x6db6db6554d344d1883162882),(183,p 0x6db6db5554d144b1483122082),(122,p 0x6db6db5554d13cb1483122082),(365,p 0x6db6d755344f34910830e1882),(244,p 0x6db6d555344f34910830e1882),(61,p 0xd9ac6154d13cd14a50e1882),(366,p 0x366318)] ?_
  decide +kernel

theorem step36 : Forces 14 118 4 [1,0,0,2,0,0,0,0,0,0,0,0,0] [3] Required := by
  refine priced 58 [(4,p 0x6db6db6d75534472906962882),(2,p 0x6db6db5554d13c62904922082),(2,p 0x1b6db5534d13c629438e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step37 : Forces 14 118 4 [1,3,0,2,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0x36db6db6daa9a649483c618830c2),(651,p 0x36db6db6baa9a2394834518828c2),(10,p 0x36db6db6aa699e39482c418820c2),(19,p 0x36db6daaaa699e314824418820c2),(340,p 0x36db6daaaa689e314824418820c2),(9,p 0x36db6daa9a689e314824418820c2),(142,p 0x36db6ba69a689a314824418820c2),(19,p 0x36db6aa69a6896294824418820c2),(113,p 0x6db356b2689e318c),(571,p 0x366b18),(3107,p 0x6b5a)] ?_
  decide +kernel

theorem step38 : Forces 14 118 4 [1,0,3,2,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 58 [(4,p 0x36db6db6baa9a2394818a3162882),(2,p 0x1b6db6d555344f18a4122082),(2,p 0x6db6d54d344f18a50e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step39 : Forces 14 118 4 [1,0,0,2,3,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 58 [(4,p 0x36db6db6baa99062873106962882),(2,p 0x36db6daaaa688e62863104922082),(2,p 0x1b6db5534d13c631438e1882),(3,p 0x1b358c0a1082),(18,p 0x6b5a)] ?_
  decide +kernel

theorem step40 : Forces 14 118 4 [1,0,0,2,0,3,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0x36db6db6daa49cc4c929079a3082),(651,p 0x36db6db6baa49cc4472906962882),(10,p 0x36db6db6aa649cc3c72905922082),(19,p 0x36db6daaaa649cc3c62904922082),(340,p 0x36db6daaaa641cc3c62904922082),(9,p 0x36db6daa9a641cc3c62904922082),(142,p 0x36db6ba69a641cc3462904922082),(19,p 0x36db6aa69a641cc2c52904922082),(113,p 0xdb66ad64d11ce70a1082),(571,p 0x1b358c0a1082),(3107,p 0x6b5a)] ?_
  decide +kernel

theorem step41 : Forces 14 118 4 [1,0,0,2,0,0,3,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(575,p 0x36db6db6a9483934c72905962882),(230,p 0x36db6daea9283913c62905922082),(344,p 0x36db6daa99283913c52904922082),(115,p 0x36db6daa99283913c52904921882),(115,p 0x36db6baa99283913c52904921882),(403,p 0x1b358c0a1082),(3218,p 0x6b5a)] ?_
  decide +kernel

theorem step42 : Forces 14 118 4 [1,0,0,2,0,0,0,3,0,0,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0x36db6db66a505534c929079a3082),(651,p 0x36db6db65a505534472906962882),(10,p 0x36db6db652504d33c72905922082),(19,p 0x36db6daa52504d33c62904922082),(340,p 0x36db6daa52504d13c62904922082),(9,p 0x36db6daa4a504d13c62904922082),(142,p 0x36db6ba64a504d13462904922082),(19,p 0x36db6aa64a504d12c52904922082),(113,p 0x6db356b12948f18c60a1082),(571,p 0x1b358c0a1082),(3107,p 0x6b5a)] ?_
  decide +kernel

theorem step43 : Forces 14 118 4 [1,0,0,2,0,0,0,0,3,0,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0x36db6d9aa49b5534c929079a3082),(651,p 0x36db6d9aa4975534472906962882),(10,p 0x36db6d9aa4954d33c72905922082),(19,p 0x36db6d94a4954d33c62904922082),(340,p 0x36db6d94a4954d13c62904922082),(9,p 0x36db6d94a4934d13c62904922082),(142,p 0xdb6d96a5134d13462904922082),(19,p 0xdb6d94a5134d12c52904922082),(113,p 0xdb66ad644f18c60a1082),(571,p 0x1b358c0a1082),(3107,p 0x6b5a)] ?_
  decide +kernel

theorem step44 : Forces 14 118 4 [1,0,0,2,0,0,0,0,0,3,0,0,0] [] Required := by
  refine priced 10001 [(19,p 0x36db66ad46db5534c929079a3082),(651,p 0x36db66ad46d75534472906962882),(10,p 0x36db66ad46d54d33c72905922082),(19,p 0x36db66ad45554d33c62904922082),(340,p 0x36db66ad45554d13c62904922082),(9,p 0x36db66ad45534d13c62904922082),(142,p 0x36db65ad44d34d13462904922082),(19,p 0xdb66ad64d34d12c52904922082),(113,p 0x36d9ab59344f18c60a1082),(571,p 0x1b358c0a1082),(3107,p 0x6b5a)] ?_
  decide +kernel

theorem step45 : Forces 14 118 4 [1,0,0,2,0,0,0,0,0,0,3,0,0] [] Required := by
  refine priced 10000 [(593,p 0x36d9ac59b6d74d34472905962882),(85,p 0x36d9ac59b5d74d33c62905922082),(169,p 0x36d9ac59b5d54d33c62904922082),(170,p 0x36d9ac59b5d34d13c62904922082),(169,p 0x36d9ac5974d344f34529048e1882),(424,p 0x36d9ac5974d344f34529038e1882),(85,p 0x36d9ac5934cf34529438a1082),(85,p 0x35ad0a1082)] ?_
  decide +kernel

theorem step46 : Forces 14 118 4 [1,0,0,2,0,0,0,0,0,0,0,3,0] [] Required := by
  refine priced 10002 [(175,p 0x366b586db6d75534482906962882),(351,p 0x366b586db6d75534472906962882),(176,p 0x366b586db6d54d33c72905962882),(351,p 0x366b586db5554d13c62904922082),(175,p 0x366b586d75534d13462904922082),(176,p 0x1b35ac18b59344f18c60a1082),(175,p 0x366b5821080a1082),(263,p 0x1b35ac0a1082)] ?_
  decide +kernel

end Pure14L118
