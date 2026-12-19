import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97081 : Forces 13 101 10 [3,1,0,0,0,8,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97082 : Forces 13 101 10 [3,1,9,0,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce7162108)] ?_
  decide +kernel

theorem step162714 : Forces 13 101 11 [3,1,0,9,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step162715 : Forces 13 101 11 [3,1,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1931492a990730f18a40a51852882942),(1,p 0x3252924d11ce61a2948),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step249055 : Forces 13 101 12 [3,1,0,9,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step249056 : Forces 13 101 12 [3,1,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step249057 : Forces 13 101 12 [3,1,0,9,10,8,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step346182 : Forces 13 101 13 [3,1,0,9,10,8,0,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346183 : Forces 13 101 13 [3,1,12,9,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730739439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step402504 : Forces 13 101 14 [3,1,0,9,10,8,12,11,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402505 : Forces 13 101 14 [3,1,13,9,10,8,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step402506 : Forces 13 101 14 [3,1,0,9,10,8,12,11,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step346184 : Forces 13 101 13 [3,1,0,9,10,8,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step402504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346185 : Forces 13 101 13 [3,1,0,9,10,8,0,11,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step249058 : Forces 13 101 12 [3,1,0,9,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346184⟩, True.intro⟩, True.intro⟩, step346185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249059 : Forces 13 101 12 [3,1,0,9,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162716 : Forces 13 101 11 [3,1,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249057⟩, step249058⟩, True.intro⟩, step249059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249060 : Forces 13 101 12 [3,1,0,9,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step402507 : Forces 13 101 14 [3,1,11,9,0,8,10,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step402508 : Forces 13 101 14 [3,1,11,9,13,8,10,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step431439 : Forces 13 101 15 [3,1,11,9,0,8,10,13,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step431440 : Forces 13 101 15 [3,1,11,9,14,8,10,13,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step431441 : Forces 13 101 15 [3,1,11,9,0,8,10,13,6,14,5,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step402509 : Forces 13 101 14 [3,1,11,9,0,8,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step431439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402510 : Forces 13 101 14 [3,1,11,9,0,8,10,0,6,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step346186 : Forces 13 101 13 [3,1,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402508⟩, True.intro⟩, True.intro⟩, step402509⟩, True.intro⟩, step402510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249061 : Forces 13 101 12 [3,1,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346186
  decide +kernel

theorem step346187 : Forces 13 101 13 [3,1,0,9,11,8,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431442 : Forces 13 101 15 [3,1,12,9,11,8,10,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431443 : Forces 13 101 15 [3,1,12,9,11,8,10,14,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step431444 : Forces 13 101 15 [3,1,12,9,11,8,10,0,6,14,5,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step402511 : Forces 13 101 14 [3,1,12,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431443⟩, True.intro⟩, step431444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346188 : Forces 13 101 13 [3,1,12,9,11,8,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402511
  decide +kernel

theorem step346189 : Forces 13 101 13 [3,1,0,9,11,8,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step346190 : Forces 13 101 13 [3,1,0,9,11,8,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249062 : Forces 13 101 12 [3,1,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346189⟩, True.intro⟩, step346190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346191 : Forces 13 101 13 [3,1,0,9,0,8,10,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346192 : Forces 13 101 13 [3,1,12,9,0,8,10,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step346193 : Forces 13 101 13 [3,1,0,9,12,8,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step346194 : Forces 13 101 13 [3,1,0,9,0,8,10,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step249063 : Forces 13 101 12 [3,1,0,9,0,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346192⟩, True.intro⟩, step346193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249064 : Forces 13 101 12 [3,1,0,9,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162717 : Forces 13 101 11 [3,1,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249061⟩, True.intro⟩, step249062⟩, True.intro⟩, True.intro⟩, step249063⟩, True.intro⟩, step249064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249065 : Forces 13 101 12 [3,1,0,9,0,8,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step402512 : Forces 13 101 14 [3,1,11,9,0,8,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step402513 : Forces 13 101 14 [3,1,11,9,13,8,0,10,6,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step402514 : Forces 13 101 14 [3,1,11,9,0,8,13,10,6,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step402515 : Forces 13 101 14 [3,1,11,9,0,8,0,10,6,13,5,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step346195 : Forces 13 101 13 [3,1,11,9,0,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402513⟩, True.intro⟩, step402514⟩, True.intro⟩, True.intro⟩, step402515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249066 : Forces 13 101 12 [3,1,11,9,0,8,0,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346195
  decide +kernel

theorem step346196 : Forces 13 101 13 [3,1,0,9,11,8,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346197 : Forces 13 101 13 [3,1,12,9,11,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346198 : Forces 13 101 13 [3,1,0,9,11,8,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346199 : Forces 13 101 13 [3,1,0,9,11,8,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249067 : Forces 13 101 12 [3,1,0,9,11,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346198⟩, True.intro⟩, True.intro⟩, step346199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346200 : Forces 13 101 13 [3,1,0,9,0,8,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346201 : Forces 13 101 13 [3,1,12,9,0,8,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346202 : Forces 13 101 13 [3,1,0,9,12,8,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step346203 : Forces 13 101 13 [3,1,0,9,0,8,11,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249068 : Forces 13 101 12 [3,1,0,9,0,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346201⟩, True.intro⟩, step346202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249069 : Forces 13 101 12 [3,1,0,9,0,8,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162718 : Forces 13 101 11 [3,1,0,9,0,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249066⟩, True.intro⟩, step249067⟩, True.intro⟩, step249068⟩, True.intro⟩, True.intro⟩, step249069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249070 : Forces 13 101 12 [3,1,0,9,0,8,0,0,6,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249071 : Forces 13 101 12 [3,1,11,9,0,8,0,0,6,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step346204 : Forces 13 101 13 [3,1,0,9,11,8,0,0,6,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step346205 : Forces 13 101 13 [3,1,12,9,11,8,0,0,6,10,5,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step346206 : Forces 13 101 13 [3,1,0,9,11,8,12,0,6,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step346207 : Forces 13 101 13 [3,1,0,9,11,8,0,12,6,10,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step249072 : Forces 13 101 12 [3,1,0,9,11,8,0,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step346204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346206⟩, step346207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249073 : Forces 13 101 12 [3,1,0,9,0,8,11,0,6,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step249074 : Forces 13 101 12 [3,1,0,9,0,8,0,11,6,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step162719 : Forces 13 101 11 [3,1,0,9,0,8,0,0,6,10,5,2] [] Required := by
  refine splitGap ?_ step249070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249071⟩, True.intro⟩, step249072⟩, True.intro⟩, step249073⟩, step249074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97083 : Forces 13 101 10 [3,1,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162715⟩, True.intro⟩, step162716⟩, True.intro⟩, step162717⟩, step162718⟩, True.intro⟩, step162719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162720 : Forces 13 101 11 [3,1,0,0,9,8,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step346208 : Forces 13 101 13 [3,1,10,0,9,8,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step346209 : Forces 13 101 13 [3,1,10,12,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c839839ca),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step402516 : Forces 13 101 14 [3,1,10,0,9,8,12,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444175 : Forces 13 101 16 [3,1,10,13,9,8,12,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444176 : Forces 13 101 16 [3,1,10,13,9,8,12,15,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step444177 : Forces 13 101 16 [3,1,10,13,9,8,12,0,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step431445 : Forces 13 101 15 [3,1,10,13,9,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step444175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444176⟩, True.intro⟩, step444177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402517 : Forces 13 101 14 [3,1,10,13,9,8,12,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431445
  decide +kernel

theorem step444178 : Forces 13 101 16 [3,1,10,0,9,8,12,13,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444179 : Forces 13 101 16 [3,1,10,15,9,8,12,13,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step444180 : Forces 13 101 16 [3,1,10,0,9,8,12,13,6,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step431446 : Forces 13 101 15 [3,1,10,0,9,8,12,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step444178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402518 : Forces 13 101 14 [3,1,10,0,9,8,12,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431446
  decide +kernel

theorem step402519 : Forces 13 101 14 [3,1,10,0,9,8,12,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step346210 : Forces 13 101 13 [3,1,10,0,9,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402518⟩, True.intro⟩, step402519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402520 : Forces 13 101 14 [3,1,10,0,9,8,0,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step444181 : Forces 13 101 16 [3,1,10,13,9,8,0,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444182 : Forces 13 101 16 [3,1,10,13,9,8,15,12,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step444183 : Forces 13 101 16 [3,1,10,13,9,8,0,12,6,15,5,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step431447 : Forces 13 101 15 [3,1,10,13,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step444181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444182⟩, True.intro⟩, True.intro⟩, step444183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402521 : Forces 13 101 14 [3,1,10,13,9,8,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431447
  decide +kernel

theorem step444184 : Forces 13 101 16 [3,1,10,0,9,8,13,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444185 : Forces 13 101 16 [3,1,10,15,9,8,13,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step444186 : Forces 13 101 16 [3,1,10,0,9,8,13,12,6,15,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step431448 : Forces 13 101 15 [3,1,10,0,9,8,13,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step444184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402522 : Forces 13 101 14 [3,1,10,0,9,8,13,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431448
  decide +kernel

theorem step402523 : Forces 13 101 14 [3,1,10,0,9,8,0,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step346211 : Forces 13 101 13 [3,1,10,0,9,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402521⟩, True.intro⟩, True.intro⟩, step402522⟩, True.intro⟩, True.intro⟩, step402523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346212 : Forces 13 101 13 [3,1,10,0,9,8,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step249075 : Forces 13 101 12 [3,1,10,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346209⟩, True.intro⟩, True.intro⟩, step346210⟩, step346211⟩, True.intro⟩, step346212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162721 : Forces 13 101 11 [3,1,10,0,9,8,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step249075
  decide +kernel

theorem step249076 : Forces 13 101 12 [3,1,0,10,9,8,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step249077 : Forces 13 101 12 [3,1,11,10,9,8,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step249078 : Forces 13 101 12 [3,1,0,10,9,8,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step249079 : Forces 13 101 12 [3,1,0,10,9,8,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step249080 : Forces 13 101 12 [3,1,0,10,9,8,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step162722 : Forces 13 101 11 [3,1,0,10,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249078⟩, step249079⟩, True.intro⟩, step249080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249081 : Forces 13 101 12 [3,1,0,0,9,8,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402524 : Forces 13 101 14 [3,1,11,0,9,8,10,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431449 : Forces 13 101 15 [3,1,11,13,9,8,10,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431450 : Forces 13 101 15 [3,1,11,13,9,8,10,14,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431451 : Forces 13 101 15 [3,1,11,13,9,8,10,0,6,14,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step402525 : Forces 13 101 14 [3,1,11,13,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431450⟩, True.intro⟩, step431451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431452 : Forces 13 101 15 [3,1,11,0,9,8,10,13,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431453 : Forces 13 101 15 [3,1,11,14,9,8,10,13,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step431454 : Forces 13 101 15 [3,1,11,0,9,8,10,13,6,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step402526 : Forces 13 101 14 [3,1,11,0,9,8,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step431452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402527 : Forces 13 101 14 [3,1,11,0,9,8,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step346213 : Forces 13 101 13 [3,1,11,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402526⟩, True.intro⟩, step402527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249082 : Forces 13 101 12 [3,1,11,0,9,8,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346213
  decide +kernel

theorem step346214 : Forces 13 101 13 [3,1,0,11,9,8,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346215 : Forces 13 101 13 [3,1,12,11,9,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step346216 : Forces 13 101 13 [3,1,0,11,9,8,10,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step346217 : Forces 13 101 13 [3,1,0,11,9,8,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step249083 : Forces 13 101 12 [3,1,0,11,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346216⟩, True.intro⟩, step346217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249084 : Forces 13 101 12 [3,1,0,0,9,8,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step249085 : Forces 13 101 12 [3,1,0,0,9,8,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162723 : Forces 13 101 11 [3,1,0,0,9,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249082⟩, step249083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249084⟩, True.intro⟩, step249085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249086 : Forces 13 101 12 [3,1,0,0,9,8,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step402528 : Forces 13 101 14 [3,1,11,0,9,8,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431455 : Forces 13 101 15 [3,1,11,13,9,8,0,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431456 : Forces 13 101 15 [3,1,11,13,9,8,14,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431457 : Forces 13 101 15 [3,1,11,13,9,8,0,10,6,14,5,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step402529 : Forces 13 101 14 [3,1,11,13,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step431455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431456⟩, True.intro⟩, True.intro⟩, step431457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431458 : Forces 13 101 15 [3,1,11,0,9,8,13,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431459 : Forces 13 101 15 [3,1,11,14,9,8,13,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step431460 : Forces 13 101 15 [3,1,11,0,9,8,13,10,6,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step402530 : Forces 13 101 14 [3,1,11,0,9,8,13,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step431458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402531 : Forces 13 101 14 [3,1,11,0,9,8,0,10,6,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step346218 : Forces 13 101 13 [3,1,11,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402529⟩, True.intro⟩, True.intro⟩, step402530⟩, True.intro⟩, True.intro⟩, step402531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249087 : Forces 13 101 12 [3,1,11,0,9,8,0,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346218
  decide +kernel

theorem step346219 : Forces 13 101 13 [3,1,0,11,9,8,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346220 : Forces 13 101 13 [3,1,12,11,9,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346221 : Forces 13 101 13 [3,1,0,11,9,8,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346222 : Forces 13 101 13 [3,1,0,11,9,8,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step249088 : Forces 13 101 12 [3,1,0,11,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346221⟩, True.intro⟩, True.intro⟩, step346222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346223 : Forces 13 101 13 [3,1,0,0,9,8,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346224 : Forces 13 101 13 [3,1,12,0,9,8,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346225 : Forces 13 101 13 [3,1,0,12,9,8,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step346226 : Forces 13 101 13 [3,1,0,0,9,8,11,10,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249089 : Forces 13 101 12 [3,1,0,0,9,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346224⟩, step346225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249090 : Forces 13 101 12 [3,1,0,0,9,8,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162724 : Forces 13 101 11 [3,1,0,0,9,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249087⟩, step249088⟩, True.intro⟩, True.intro⟩, step249089⟩, True.intro⟩, True.intro⟩, step249090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162725 : Forces 13 101 11 [3,1,0,0,9,8,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step97084 : Forces 13 101 10 [3,1,0,0,9,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162721⟩, step162722⟩, True.intro⟩, True.intro⟩, step162723⟩, step162724⟩, True.intro⟩, step162725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162726 : Forces 13 101 11 [3,1,0,0,0,8,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step346227 : Forces 13 101 13 [3,1,10,0,0,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step402532 : Forces 13 101 14 [3,1,10,12,0,8,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step444187 : Forces 13 101 16 [3,1,10,12,13,8,9,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444188 : Forces 13 101 16 [3,1,10,12,13,8,9,15,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step444189 : Forces 13 101 16 [3,1,10,12,13,8,9,0,6,15,5,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step431461 : Forces 13 101 15 [3,1,10,12,13,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step444187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444188⟩, True.intro⟩, step444189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402533 : Forces 13 101 14 [3,1,10,12,13,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431461
  decide +kernel

theorem step402534 : Forces 13 101 14 [3,1,10,12,0,8,9,13,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step402535 : Forces 13 101 14 [3,1,10,12,0,8,9,0,6,13,5,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step346228 : Forces 13 101 13 [3,1,10,12,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402533⟩, True.intro⟩, True.intro⟩, step402534⟩, True.intro⟩, step402535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402536 : Forces 13 101 14 [3,1,10,0,12,8,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444190 : Forces 13 101 16 [3,1,10,13,12,8,9,0,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444191 : Forces 13 101 16 [3,1,10,13,12,8,9,15,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step444192 : Forces 13 101 16 [3,1,10,13,12,8,9,0,6,15,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step431462 : Forces 13 101 15 [3,1,10,13,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step444190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444191⟩, True.intro⟩, step444192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402537 : Forces 13 101 14 [3,1,10,13,12,8,9,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431462
  decide +kernel

theorem step444193 : Forces 13 101 16 [3,1,10,0,12,8,9,13,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444194 : Forces 13 101 16 [3,1,10,15,12,8,9,13,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step444195 : Forces 13 101 16 [3,1,10,0,12,8,9,13,6,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step431463 : Forces 13 101 15 [3,1,10,0,12,8,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step444193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402538 : Forces 13 101 14 [3,1,10,0,12,8,9,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431463
  decide +kernel

theorem step402539 : Forces 13 101 14 [3,1,10,0,12,8,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346229 : Forces 13 101 13 [3,1,10,0,12,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402538⟩, True.intro⟩, step402539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402540 : Forces 13 101 14 [3,1,10,0,0,8,9,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step402541 : Forces 13 101 14 [3,1,10,13,0,8,9,12,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step402542 : Forces 13 101 14 [3,1,10,0,13,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step402543 : Forces 13 101 14 [3,1,10,0,0,8,9,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step346230 : Forces 13 101 13 [3,1,10,0,0,8,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402541⟩, step402542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346231 : Forces 13 101 13 [3,1,10,0,0,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249091 : Forces 13 101 12 [3,1,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346228⟩, step346229⟩, True.intro⟩, True.intro⟩, step346230⟩, True.intro⟩, step346231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162727 : Forces 13 101 11 [3,1,10,0,0,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step249091
  decide +kernel

theorem step249092 : Forces 13 101 12 [3,1,0,10,0,8,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step402544 : Forces 13 101 14 [3,1,11,10,0,8,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step402545 : Forces 13 101 14 [3,1,11,10,13,8,9,0,6,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step402546 : Forces 13 101 14 [3,1,11,10,0,8,9,13,6,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step402547 : Forces 13 101 14 [3,1,11,10,0,8,9,0,6,13,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x1321071a2948),(5000,p 0x8420294a)] ?_
  decide +kernel

theorem step346232 : Forces 13 101 13 [3,1,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402545⟩, True.intro⟩, True.intro⟩, step402546⟩, True.intro⟩, step402547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249093 : Forces 13 101 12 [3,1,11,10,0,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346232
  decide +kernel

theorem step346233 : Forces 13 101 13 [3,1,0,10,11,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431464 : Forces 13 101 15 [3,1,12,10,11,8,9,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431465 : Forces 13 101 15 [3,1,12,10,11,8,9,14,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431466 : Forces 13 101 15 [3,1,12,10,11,8,9,0,6,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402548 : Forces 13 101 14 [3,1,12,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431465⟩, True.intro⟩, step431466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346234 : Forces 13 101 13 [3,1,12,10,11,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402548
  decide +kernel

theorem step346235 : Forces 13 101 13 [3,1,0,10,11,8,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step346236 : Forces 13 101 13 [3,1,0,10,11,8,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249094 : Forces 13 101 12 [3,1,0,10,11,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346235⟩, True.intro⟩, step346236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249095 : Forces 13 101 12 [3,1,0,10,0,8,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step249096 : Forces 13 101 12 [3,1,0,10,0,8,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step162728 : Forces 13 101 11 [3,1,0,10,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249093⟩, True.intro⟩, step249094⟩, True.intro⟩, True.intro⟩, step249095⟩, True.intro⟩, step249096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249097 : Forces 13 101 12 [3,1,0,0,10,8,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402549 : Forces 13 101 14 [3,1,11,0,10,8,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431467 : Forces 13 101 15 [3,1,11,13,10,8,9,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431468 : Forces 13 101 15 [3,1,11,13,10,8,9,14,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step431469 : Forces 13 101 15 [3,1,11,13,10,8,9,0,6,14,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step402550 : Forces 13 101 14 [3,1,11,13,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431468⟩, True.intro⟩, step431469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431470 : Forces 13 101 15 [3,1,11,0,10,8,9,13,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431471 : Forces 13 101 15 [3,1,11,14,10,8,9,13,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step431472 : Forces 13 101 15 [3,1,11,0,10,8,9,13,6,14,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step402551 : Forces 13 101 14 [3,1,11,0,10,8,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step431470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402552 : Forces 13 101 14 [3,1,11,0,10,8,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step346237 : Forces 13 101 13 [3,1,11,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402551⟩, True.intro⟩, step402552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249098 : Forces 13 101 12 [3,1,11,0,10,8,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346237
  decide +kernel

theorem step346238 : Forces 13 101 13 [3,1,0,11,10,8,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346239 : Forces 13 101 13 [3,1,12,11,10,8,9,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step346240 : Forces 13 101 13 [3,1,0,11,10,8,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step346241 : Forces 13 101 13 [3,1,0,11,10,8,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249099 : Forces 13 101 12 [3,1,0,11,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346240⟩, True.intro⟩, step346241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249100 : Forces 13 101 12 [3,1,0,0,10,8,9,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step249101 : Forces 13 101 12 [3,1,0,0,10,8,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162729 : Forces 13 101 11 [3,1,0,0,10,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249098⟩, step249099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249100⟩, True.intro⟩, step249101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249102 : Forces 13 101 12 [3,1,0,0,0,8,9,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step402553 : Forces 13 101 14 [3,1,11,0,0,8,9,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step402554 : Forces 13 101 14 [3,1,11,13,0,8,9,10,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step431473 : Forces 13 101 15 [3,1,11,0,13,8,9,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431474 : Forces 13 101 15 [3,1,11,14,13,8,9,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step431475 : Forces 13 101 15 [3,1,11,0,13,8,9,10,6,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step402555 : Forces 13 101 14 [3,1,11,0,13,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step431473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402556 : Forces 13 101 14 [3,1,11,0,0,8,9,10,6,13,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step346242 : Forces 13 101 13 [3,1,11,0,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402554⟩, step402555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249103 : Forces 13 101 12 [3,1,11,0,0,8,9,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346242
  decide +kernel

theorem step346243 : Forces 13 101 13 [3,1,0,11,0,8,9,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346244 : Forces 13 101 13 [3,1,12,11,0,8,9,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402557 : Forces 13 101 14 [3,1,0,11,12,8,9,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402558 : Forces 13 101 14 [3,1,13,11,12,8,9,10,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step402559 : Forces 13 101 14 [3,1,0,11,12,8,9,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346245 : Forces 13 101 13 [3,1,0,11,12,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346246 : Forces 13 101 13 [3,1,0,11,0,8,9,10,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249104 : Forces 13 101 12 [3,1,0,11,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346244⟩, True.intro⟩, step346245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249105 : Forces 13 101 12 [3,1,0,0,11,8,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step249106 : Forces 13 101 12 [3,1,0,0,0,8,9,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162730 : Forces 13 101 11 [3,1,0,0,0,8,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249103⟩, step249104⟩, step249105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162731 : Forces 13 101 11 [3,1,0,0,0,8,9,0,6,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step97085 : Forces 13 101 10 [3,1,0,0,0,8,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162727⟩, step162728⟩, step162729⟩, True.intro⟩, True.intro⟩, step162730⟩, True.intro⟩, step162731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162732 : Forces 13 101 11 [3,1,0,0,0,8,0,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step162733 : Forces 13 101 11 [3,1,10,0,0,8,0,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step249107 : Forces 13 101 12 [3,1,0,10,0,8,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249108 : Forces 13 101 12 [3,1,11,10,0,8,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346247 : Forces 13 101 13 [3,1,0,10,11,8,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step431476 : Forces 13 101 15 [3,1,12,10,11,8,0,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431477 : Forces 13 101 15 [3,1,12,10,11,8,14,9,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431478 : Forces 13 101 15 [3,1,12,10,11,8,0,9,6,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402560 : Forces 13 101 14 [3,1,12,10,11,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step431476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431477⟩, True.intro⟩, True.intro⟩, step431478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346248 : Forces 13 101 13 [3,1,12,10,11,8,0,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402560
  decide +kernel

theorem step346249 : Forces 13 101 13 [3,1,0,10,11,8,12,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step346250 : Forces 13 101 13 [3,1,0,10,11,8,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249109 : Forces 13 101 12 [3,1,0,10,11,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346249⟩, True.intro⟩, True.intro⟩, step346250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346251 : Forces 13 101 13 [3,1,0,10,0,8,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346252 : Forces 13 101 13 [3,1,12,10,0,8,11,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step346253 : Forces 13 101 13 [3,1,0,10,12,8,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step346254 : Forces 13 101 13 [3,1,0,10,0,8,11,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249110 : Forces 13 101 12 [3,1,0,10,0,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346252⟩, True.intro⟩, step346253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249111 : Forces 13 101 12 [3,1,0,10,0,8,0,9,6,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step162734 : Forces 13 101 11 [3,1,0,10,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249108⟩, True.intro⟩, step249109⟩, True.intro⟩, step249110⟩, True.intro⟩, True.intro⟩, step249111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249112 : Forces 13 101 12 [3,1,0,0,10,8,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249113 : Forces 13 101 12 [3,1,11,0,10,8,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346255 : Forces 13 101 13 [3,1,0,11,10,8,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step431479 : Forces 13 101 15 [3,1,12,11,10,8,0,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431480 : Forces 13 101 15 [3,1,12,11,10,8,14,9,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431481 : Forces 13 101 15 [3,1,12,11,10,8,0,9,6,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402561 : Forces 13 101 14 [3,1,12,11,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step431479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431480⟩, True.intro⟩, True.intro⟩, step431481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346256 : Forces 13 101 13 [3,1,12,11,10,8,0,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402561
  decide +kernel

theorem step346257 : Forces 13 101 13 [3,1,0,11,10,8,12,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step346258 : Forces 13 101 13 [3,1,0,11,10,8,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step249114 : Forces 13 101 12 [3,1,0,11,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346257⟩, True.intro⟩, True.intro⟩, step346258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346259 : Forces 13 101 13 [3,1,0,0,10,8,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431482 : Forces 13 101 15 [3,1,12,0,10,8,11,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431483 : Forces 13 101 15 [3,1,12,14,10,8,11,9,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step431484 : Forces 13 101 15 [3,1,12,0,10,8,11,9,6,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step402562 : Forces 13 101 14 [3,1,12,0,10,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step431482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346260 : Forces 13 101 13 [3,1,12,0,10,8,11,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402562
  decide +kernel

theorem step402563 : Forces 13 101 14 [3,1,0,12,10,8,11,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402564 : Forces 13 101 14 [3,1,13,12,10,8,11,9,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step402565 : Forces 13 101 14 [3,1,0,12,10,8,11,9,6,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step346261 : Forces 13 101 13 [3,1,0,12,10,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346262 : Forces 13 101 13 [3,1,0,0,10,8,11,9,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249115 : Forces 13 101 12 [3,1,0,0,10,8,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346260⟩, step346261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249116 : Forces 13 101 12 [3,1,0,0,10,8,0,9,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162735 : Forces 13 101 11 [3,1,0,0,10,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249113⟩, step249114⟩, True.intro⟩, True.intro⟩, step249115⟩, True.intro⟩, True.intro⟩, step249116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249117 : Forces 13 101 12 [3,1,0,0,0,8,10,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step249118 : Forces 13 101 12 [3,1,11,0,0,8,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346263 : Forces 13 101 13 [3,1,0,11,0,8,10,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346264 : Forces 13 101 13 [3,1,12,11,0,8,10,9,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step402566 : Forces 13 101 14 [3,1,0,11,12,8,10,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402567 : Forces 13 101 14 [3,1,13,11,12,8,10,9,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step402568 : Forces 13 101 14 [3,1,0,11,12,8,10,9,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346265 : Forces 13 101 13 [3,1,0,11,12,8,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346266 : Forces 13 101 13 [3,1,0,11,0,8,10,9,6,12,5,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step249119 : Forces 13 101 12 [3,1,0,11,0,8,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346264⟩, True.intro⟩, step346265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249120 : Forces 13 101 12 [3,1,0,0,11,8,10,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step249121 : Forces 13 101 12 [3,1,0,0,0,8,10,9,6,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step162736 : Forces 13 101 11 [3,1,0,0,0,8,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249118⟩, step249119⟩, step249120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162737 : Forces 13 101 11 [3,1,0,0,0,8,0,9,6,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step97086 : Forces 13 101 10 [3,1,0,0,0,8,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step162732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162733⟩, step162734⟩, step162735⟩, True.intro⟩, step162736⟩, True.intro⟩, True.intro⟩, step162737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97087 : Forces 13 101 10 [3,1,0,0,0,8,0,0,6,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47235 : Forces 13 101 9 [3,1,0,0,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step97081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97082⟩, step97083⟩, step97084⟩, True.intro⟩, step97085⟩, step97086⟩, True.intro⟩, step97087⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
