import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22620 : Forces 13 101 9 [1,2,0,7,0,5,0,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step22621 : Forces 13 101 9 [1,2,8,7,0,5,0,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22622 : Forces 13 101 9 [1,2,0,7,8,5,0,0,0,0,4,6] [] Required := by
  refine priced 9999 [(526,p 0x32cb2a92730839441c834618830c2),(176,p 0x32cae992730839441c834618830c2),(175,p 0x32cae990730739439c82c518828c2),(702,p 0x2e9a239ce),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step50837 : Forces 13 101 10 [1,2,0,7,0,5,8,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step50838 : Forces 13 101 10 [1,2,9,7,0,5,8,0,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step50839 : Forces 13 101 10 [1,2,0,7,9,5,8,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step166176 : Forces 13 101 12 [1,2,0,7,0,5,8,9,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166177 : Forces 13 101 12 [1,2,11,7,0,5,8,9,0,0,4,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step166178 : Forces 13 101 12 [1,2,0,7,11,5,8,9,0,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0x659312814938a4984a4a34618830c2),(227,p 0x32c98940949c4a4c34618830c2),(114,p 0xcaa4a5024318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166179 : Forces 13 101 12 [1,2,0,7,0,5,8,9,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step253439 : Forces 13 101 13 [1,2,0,7,0,5,8,9,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253440 : Forces 13 101 13 [1,2,12,7,0,5,8,9,0,11,4,6] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step253441 : Forces 13 101 13 [1,2,0,7,12,5,8,9,0,11,4,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step253442 : Forces 13 101 13 [1,2,0,7,0,5,8,9,12,11,4,6] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166180 : Forces 13 101 12 [1,2,0,7,0,5,8,9,0,11,4,6] [] Required := by
  refine splitGap ?_ step253439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253440⟩, True.intro⟩, step253441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101324 : Forces 13 101 11 [1,2,0,7,0,5,8,9,0,0,4,6] [] Required := by
  refine splitGap ?_ step166176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166177⟩, True.intro⟩, step166178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166179⟩, step166180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50840 : Forces 13 101 10 [1,2,0,7,0,5,8,9,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101324
  decide +kernel

theorem step50841 : Forces 13 101 10 [1,2,0,7,0,5,8,0,9,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step50842 : Forces 13 101 10 [1,2,0,7,0,5,8,0,0,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22623 : Forces 13 101 9 [1,2,0,7,0,5,8,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50838⟩, True.intro⟩, step50839⟩, True.intro⟩, True.intro⟩, step50840⟩, step50841⟩, step50842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50843 : Forces 13 101 10 [1,2,0,7,0,5,0,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50844 : Forces 13 101 10 [1,2,9,7,0,5,0,8,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step50845 : Forces 13 101 10 [1,2,0,7,9,5,0,8,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step166181 : Forces 13 101 12 [1,2,0,7,0,5,9,8,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166182 : Forces 13 101 12 [1,2,11,7,0,5,9,8,0,0,4,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step166183 : Forces 13 101 12 [1,2,0,7,11,5,9,8,0,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0x659312814938a4984a4a34618830c2),(227,p 0x32c98940949c4a4c34618830c2),(114,p 0xcaa4a5024318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166184 : Forces 13 101 12 [1,2,0,7,0,5,9,8,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step253443 : Forces 13 101 13 [1,2,0,7,0,5,9,8,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253444 : Forces 13 101 13 [1,2,12,7,0,5,9,8,0,11,4,6] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step253445 : Forces 13 101 13 [1,2,0,7,12,5,9,8,0,11,4,6] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step253446 : Forces 13 101 13 [1,2,0,7,0,5,9,8,12,11,4,6] [] Required := by
  refine priced 10005 [(50,p 0x2a494844718838c2),(148,p 0x26494844718838c2),(50,p 0x26494834618830c2),(1039,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step166185 : Forces 13 101 12 [1,2,0,7,0,5,9,8,0,11,4,6] [] Required := by
  refine splitGap ?_ step253443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253444⟩, True.intro⟩, step253445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101325 : Forces 13 101 11 [1,2,0,7,0,5,9,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step166181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166182⟩, True.intro⟩, step166183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166184⟩, step166185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50846 : Forces 13 101 10 [1,2,0,7,0,5,9,8,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101325
  decide +kernel

theorem step166186 : Forces 13 101 12 [1,2,0,7,0,5,0,8,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166187 : Forces 13 101 12 [1,2,11,7,0,5,0,8,9,0,4,6] [] Required := by
  refine priced 10002 [(392,p 0xc98a48c52099273111ca40c51862883142),(588,p 0x19314914a41324e61e3148),(393,p 0xc98a49320e61e3148)] ?_
  decide +kernel

theorem step166188 : Forces 13 101 12 [1,2,0,7,11,5,0,8,9,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0xc98a48c520a94730939441c834618830c2),(227,p 0xc98a48c520992730839439c834618830c2),(114,p 0x32529244839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166189 : Forces 13 101 12 [1,2,0,7,0,5,11,8,9,0,4,6] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step166190 : Forces 13 101 12 [1,2,0,7,0,5,0,8,9,11,4,6] [] Required := by
  refine priced 5000 [(128,p 0x1524e622414834618830c2),(385,p 0x1324e61e39482c418820c2),(128,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step101326 : Forces 13 101 11 [1,2,0,7,0,5,0,8,9,0,4,6] [] Required := by
  refine splitGap ?_ step166186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166187⟩, True.intro⟩, step166188⟩, True.intro⟩, step166189⟩, True.intro⟩, True.intro⟩, step166190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50847 : Forces 13 101 10 [1,2,0,7,0,5,0,8,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101326
  decide +kernel

theorem step166191 : Forces 13 101 12 [1,2,0,7,0,5,0,8,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166192 : Forces 13 101 12 [1,2,11,7,0,5,0,8,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step253447 : Forces 13 101 13 [1,2,0,7,11,5,0,8,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253448 : Forces 13 101 13 [1,2,12,7,11,5,0,8,0,9,4,6] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404116 : Forces 13 101 15 [1,2,0,7,11,5,12,8,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404117 : Forces 13 101 15 [1,2,14,7,11,5,12,8,0,9,4,6] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step404118 : Forces 13 101 15 [1,2,0,7,11,5,12,8,14,9,4,6] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step349353 : Forces 13 101 14 [1,2,0,7,11,5,12,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step404116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253449 : Forces 13 101 13 [1,2,0,7,11,5,12,8,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349353
  decide +kernel

theorem step253450 : Forces 13 101 13 [1,2,0,7,11,5,0,8,12,9,4,6] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step166193 : Forces 13 101 12 [1,2,0,7,11,5,0,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step253447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253449⟩, True.intro⟩, step253450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166194 : Forces 13 101 12 [1,2,0,7,0,5,11,8,0,9,4,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166195 : Forces 13 101 12 [1,2,0,7,0,5,0,8,11,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101327 : Forces 13 101 11 [1,2,0,7,0,5,0,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step166191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166192⟩, True.intro⟩, step166193⟩, True.intro⟩, step166194⟩, True.intro⟩, step166195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50848 : Forces 13 101 10 [1,2,0,7,0,5,0,8,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101327
  decide +kernel

theorem step22624 : Forces 13 101 9 [1,2,0,7,0,5,0,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50844⟩, True.intro⟩, step50845⟩, True.intro⟩, step50846⟩, True.intro⟩, step50847⟩, step50848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50849 : Forces 13 101 10 [1,2,0,7,0,5,0,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50850 : Forces 13 101 10 [1,2,9,7,0,5,0,0,8,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step50851 : Forces 13 101 10 [1,2,0,7,9,5,0,0,8,0,4,6] [] Required := by
  refine priced 10002 [(185,p 0x19314932a94730939441c834618830c2),(371,p 0x19314932a92730839439c834618830c2),(555,p 0x1931492a990730739439c824418820c2)] ?_
  decide +kernel

theorem step50852 : Forces 13 101 10 [1,2,0,7,0,5,9,0,8,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step50853 : Forces 13 101 10 [1,2,0,7,0,5,0,9,8,0,4,6] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step50854 : Forces 13 101 10 [1,2,0,7,0,5,0,0,8,9,4,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step22625 : Forces 13 101 9 [1,2,0,7,0,5,0,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step50849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50850⟩, True.intro⟩, step50851⟩, True.intro⟩, step50852⟩, step50853⟩, True.intro⟩, step50854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50855 : Forces 13 101 10 [1,2,0,7,0,5,0,0,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50856 : Forces 13 101 10 [1,2,9,7,0,5,0,0,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step50857 : Forces 13 101 10 [1,2,0,7,9,5,0,0,0,8,4,6] [] Required := by
  refine priced 10003 [(556,p 0xcb2a92730839441c834618830c2),(555,p 0xcaa890730739439c824418820c2),(556,p 0x9a239ce)] ?_
  decide +kernel

theorem step50858 : Forces 13 101 10 [1,2,0,7,0,5,9,0,0,8,4,6] [] Required := by
  refine priced 10002 [(1111,p 0xcaa4a0e21061e394824418820c2),(556,p 0xba6420e21061e314824418820c2),(555,p 0x8420294a),(556,p 0x4210)] ?_
  decide +kernel

theorem step166196 : Forces 13 101 12 [1,2,0,7,0,5,0,9,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166197 : Forces 13 101 12 [1,2,11,7,0,5,0,9,0,8,4,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step166198 : Forces 13 101 12 [1,2,0,7,11,5,0,9,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step349354 : Forces 13 101 14 [1,2,0,7,0,5,11,9,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349355 : Forces 13 101 14 [1,2,13,7,0,5,11,9,0,8,4,6] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step349356 : Forces 13 101 14 [1,2,0,7,13,5,11,9,0,8,4,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step349357 : Forces 13 101 14 [1,2,0,7,0,5,11,9,13,8,4,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step253451 : Forces 13 101 13 [1,2,0,7,0,5,11,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step349354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349355⟩, True.intro⟩, step349356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166199 : Forces 13 101 12 [1,2,0,7,0,5,11,9,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253451
  decide +kernel

theorem step166200 : Forces 13 101 12 [1,2,0,7,0,5,0,9,11,8,4,6] [] Required := by
  refine priced 25 [(1,p 0x1324e622394834418820c2),(1,p 0x1120e61e394824418820c2),(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824418818c2)] ?_
  decide +kernel

theorem step101328 : Forces 13 101 11 [1,2,0,7,0,5,0,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step166196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166197⟩, True.intro⟩, step166198⟩, True.intro⟩, step166199⟩, True.intro⟩, step166200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50859 : Forces 13 101 10 [1,2,0,7,0,5,0,9,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101328
  decide +kernel

theorem step50860 : Forces 13 101 10 [1,2,0,7,0,5,0,0,9,8,4,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step22626 : Forces 13 101 9 [1,2,0,7,0,5,0,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step50855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50856⟩, True.intro⟩, step50857⟩, True.intro⟩, step50858⟩, step50859⟩, step50860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10567 : Forces 13 101 8 [1,2,0,7,0,5,0,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22621⟩, True.intro⟩, step22622⟩, True.intro⟩, step22623⟩, step22624⟩, step22625⟩, step22626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22627 : Forces 13 101 9 [1,2,0,0,7,5,0,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step22628 : Forces 13 101 9 [1,2,8,0,7,5,0,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22629 : Forces 13 101 9 [1,2,0,8,7,5,0,0,0,0,4,6] [] Required := by
  refine priced 9999 [(526,p 0x32cb2a92730839441c834618830c2),(176,p 0x32cae992730839441c834618830c2),(175,p 0x32cae990730739439c82c518828c2),(702,p 0x2e9a239ce),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step50861 : Forces 13 101 10 [1,2,0,0,7,5,8,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step50862 : Forces 13 101 10 [1,2,9,0,7,5,8,0,0,0,4,6] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step50863 : Forces 13 101 10 [1,2,0,9,7,5,8,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step50864 : Forces 13 101 10 [1,2,0,0,7,5,8,9,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166201 : Forces 13 101 12 [1,2,0,0,7,5,8,0,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166202 : Forces 13 101 12 [1,2,11,0,7,5,8,0,9,0,4,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step166203 : Forces 13 101 12 [1,2,0,11,7,5,8,0,9,0,4,6] [] Required := by
  refine priced 10001 [(952,p 0x64c524b928389418420a2c518828c2),(477,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step166204 : Forces 13 101 12 [1,2,0,0,7,5,8,11,9,0,4,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step166205 : Forces 13 101 12 [1,2,0,0,7,5,8,0,9,11,4,6] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step101329 : Forces 13 101 11 [1,2,0,0,7,5,8,0,9,0,4,6] [] Required := by
  refine splitGap ?_ step166201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166202⟩, step166203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166204⟩, True.intro⟩, step166205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50865 : Forces 13 101 10 [1,2,0,0,7,5,8,0,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101329
  decide +kernel

theorem step50866 : Forces 13 101 10 [1,2,0,0,7,5,8,0,0,9,4,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step22630 : Forces 13 101 9 [1,2,0,0,7,5,8,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50862⟩, step50863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50864⟩, step50865⟩, step50866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50867 : Forces 13 101 10 [1,2,0,0,7,5,0,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50868 : Forces 13 101 10 [1,2,9,0,7,5,0,8,0,0,4,6] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step50869 : Forces 13 101 10 [1,2,0,9,7,5,0,8,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step50870 : Forces 13 101 10 [1,2,0,0,7,5,9,8,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166206 : Forces 13 101 12 [1,2,0,0,7,5,0,8,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166207 : Forces 13 101 12 [1,2,11,0,7,5,0,8,9,0,4,6] [] Required := by
  refine priced 10000 [(625,p 0xc98a48c520992730939478c41862083102),(208,p 0x325a923c73982108),(1667,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step166208 : Forces 13 101 12 [1,2,0,11,7,5,0,8,9,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0xc98a48c520a94730939441c834618830c2),(227,p 0xc98a48c520992730839439c834618830c2),(114,p 0x32529244839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166209 : Forces 13 101 12 [1,2,0,0,7,5,11,8,9,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x326292314816a38f34618830c2),(666,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step349358 : Forces 13 101 14 [1,2,0,0,7,5,0,8,9,11,4,6] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step349359 : Forces 13 101 14 [1,2,13,0,7,5,0,8,9,11,4,6] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349360 : Forces 13 101 14 [1,2,0,13,7,5,0,8,9,11,4,6] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step349361 : Forces 13 101 14 [1,2,0,0,7,5,13,8,9,11,4,6] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step253452 : Forces 13 101 13 [1,2,0,0,7,5,0,8,9,11,4,6] [] Required := by
  refine splitGap ?_ step349358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349359⟩, step349360⟩, True.intro⟩, True.intro⟩, step349361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166210 : Forces 13 101 12 [1,2,0,0,7,5,0,8,9,11,4,6] [] Required := by
  refine advance 4 6 ?_ step253452
  decide +kernel

theorem step101330 : Forces 13 101 11 [1,2,0,0,7,5,0,8,9,0,4,6] [] Required := by
  refine splitGap ?_ step166206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166207⟩, step166208⟩, True.intro⟩, True.intro⟩, step166209⟩, True.intro⟩, True.intro⟩, step166210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50871 : Forces 13 101 10 [1,2,0,0,7,5,0,8,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101330
  decide +kernel

theorem step166211 : Forces 13 101 12 [1,2,0,0,7,5,0,8,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166212 : Forces 13 101 12 [1,2,11,0,7,5,0,8,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166213 : Forces 13 101 12 [1,2,0,11,7,5,0,8,0,9,4,6] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step166214 : Forces 13 101 12 [1,2,0,0,7,5,11,8,0,9,4,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166215 : Forces 13 101 12 [1,2,0,0,7,5,0,8,11,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101331 : Forces 13 101 11 [1,2,0,0,7,5,0,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step166211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166212⟩, step166213⟩, True.intro⟩, True.intro⟩, step166214⟩, True.intro⟩, step166215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50872 : Forces 13 101 10 [1,2,0,0,7,5,0,8,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101331
  decide +kernel

theorem step22631 : Forces 13 101 9 [1,2,0,0,7,5,0,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50868⟩, step50869⟩, True.intro⟩, True.intro⟩, step50870⟩, True.intro⟩, step50871⟩, step50872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50873 : Forces 13 101 10 [1,2,0,0,7,5,0,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50874 : Forces 13 101 10 [1,2,9,0,7,5,0,0,8,0,4,6] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step50875 : Forces 13 101 10 [1,2,0,9,7,5,0,0,8,0,4,6] [] Required := by
  refine priced 9997 [(238,p 0x19314932a94730939441c834618830c2),(476,p 0x19314932a92730939439c834618830c2),(476,p 0xc96a4933c739839ca1c318818c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step166216 : Forces 13 101 12 [1,2,0,0,7,5,9,0,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166217 : Forces 13 101 12 [1,2,11,0,7,5,9,0,8,0,4,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step166218 : Forces 13 101 12 [1,2,0,11,7,5,9,0,8,0,4,6] [] Required := by
  refine priced 10001 [(952,p 0x64c524b928389418420a2c518828c2),(477,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step166219 : Forces 13 101 12 [1,2,0,0,7,5,9,11,8,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x326292314816a38f34618830c2),(666,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step166220 : Forces 13 101 12 [1,2,0,0,7,5,9,0,8,11,4,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step101332 : Forces 13 101 11 [1,2,0,0,7,5,9,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step166216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166217⟩, step166218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166219⟩, True.intro⟩, step166220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50876 : Forces 13 101 10 [1,2,0,0,7,5,9,0,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101332
  decide +kernel

theorem step166221 : Forces 13 101 12 [1,2,0,0,7,5,0,9,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166222 : Forces 13 101 12 [1,2,11,0,7,5,0,9,8,0,4,6] [] Required := by
  refine priced 10000 [(625,p 0xc98a48c520992730939478c41862083102),(208,p 0x325a923c73982108),(1667,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step166223 : Forces 13 101 12 [1,2,0,11,7,5,0,9,8,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0xc98a48c520a94730939441c834618830c2),(227,p 0xc98a48c520992730839439c834618830c2),(114,p 0x32529244839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166224 : Forces 13 101 12 [1,2,0,0,7,5,11,9,8,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x326292314816a38f34618830c2),(666,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step349362 : Forces 13 101 14 [1,2,0,0,7,5,0,9,8,11,4,6] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step349363 : Forces 13 101 14 [1,2,13,0,7,5,0,9,8,11,4,6] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349364 : Forces 13 101 14 [1,2,0,13,7,5,0,9,8,11,4,6] [] Required := by
  refine priced 11 [(1,p 0xa92730939439c834618828c2)] ?_
  decide +kernel

theorem step349365 : Forces 13 101 14 [1,2,0,0,7,5,13,9,8,11,4,6] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step253453 : Forces 13 101 13 [1,2,0,0,7,5,0,9,8,11,4,6] [] Required := by
  refine splitGap ?_ step349362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349363⟩, step349364⟩, True.intro⟩, True.intro⟩, step349365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166225 : Forces 13 101 12 [1,2,0,0,7,5,0,9,8,11,4,6] [] Required := by
  refine advance 4 6 ?_ step253453
  decide +kernel

theorem step101333 : Forces 13 101 11 [1,2,0,0,7,5,0,9,8,0,4,6] [] Required := by
  refine splitGap ?_ step166221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166222⟩, step166223⟩, True.intro⟩, True.intro⟩, step166224⟩, True.intro⟩, True.intro⟩, step166225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50877 : Forces 13 101 10 [1,2,0,0,7,5,0,9,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101333
  decide +kernel

theorem step50878 : Forces 13 101 10 [1,2,0,0,7,5,0,0,8,9,4,6] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22632 : Forces 13 101 9 [1,2,0,0,7,5,0,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step50873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50874⟩, step50875⟩, True.intro⟩, True.intro⟩, step50876⟩, step50877⟩, True.intro⟩, step50878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22633 : Forces 13 101 9 [1,2,0,0,7,5,0,0,0,8,4,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step10568 : Forces 13 101 8 [1,2,0,0,7,5,0,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22628⟩, step22629⟩, True.intro⟩, True.intro⟩, step22630⟩, step22631⟩, step22632⟩, step22633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22634 : Forces 13 101 9 [1,2,0,0,0,5,7,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step22635 : Forces 13 101 9 [1,2,8,0,0,5,7,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step50879 : Forces 13 101 10 [1,2,0,8,0,5,7,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step50880 : Forces 13 101 10 [1,2,9,8,0,5,7,0,0,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step50881 : Forces 13 101 10 [1,2,0,8,9,5,7,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step50882 : Forces 13 101 10 [1,2,0,8,0,5,7,9,0,0,4,6] [] Required := by
  refine priced 10003 [(556,p 0x1964a4a04a4e252622394824418820c2),(1111,p 0xcae4a5025271e314824418820c2),(555,p 0xa528294a)] ?_
  decide +kernel

theorem step50883 : Forces 13 101 10 [1,2,0,8,0,5,7,0,9,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step50884 : Forces 13 101 10 [1,2,0,8,0,5,7,0,0,9,4,6] [] Required := by
  refine priced 10002 [(1111,p 0xcaa4a0e21061e394824418820c2),(556,p 0xba6420e21061e314824418820c2),(555,p 0x8420294a),(556,p 0x4210)] ?_
  decide +kernel

theorem step22636 : Forces 13 101 9 [1,2,0,8,0,5,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50880⟩, True.intro⟩, step50881⟩, True.intro⟩, True.intro⟩, step50882⟩, step50883⟩, step50884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50885 : Forces 13 101 10 [1,2,0,0,8,5,7,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step50886 : Forces 13 101 10 [1,2,9,0,8,5,7,0,0,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step50887 : Forces 13 101 10 [1,2,0,9,8,5,7,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step50888 : Forces 13 101 10 [1,2,0,0,8,5,7,9,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166226 : Forces 13 101 12 [1,2,0,0,8,5,7,0,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166227 : Forces 13 101 12 [1,2,11,0,8,5,7,0,9,0,4,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166228 : Forces 13 101 12 [1,2,0,11,8,5,7,0,9,0,4,6] [] Required := by
  refine priced 9993 [(206,p 0xc98a499310718830b4144a083c718838c2),(59,p 0xc98a497250712830941442083c718838c2),(1003,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step166229 : Forces 13 101 12 [1,2,0,0,8,5,7,11,9,0,4,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step166230 : Forces 13 101 12 [1,2,0,0,8,5,7,0,9,11,4,6] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step101334 : Forces 13 101 11 [1,2,0,0,8,5,7,0,9,0,4,6] [] Required := by
  refine splitGap ?_ step166226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166227⟩, step166228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166229⟩, True.intro⟩, step166230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50889 : Forces 13 101 10 [1,2,0,0,8,5,7,0,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101334
  decide +kernel

theorem step50890 : Forces 13 101 10 [1,2,0,0,8,5,7,0,0,9,4,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22637 : Forces 13 101 9 [1,2,0,0,8,5,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50886⟩, step50887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50888⟩, step50889⟩, step50890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50891 : Forces 13 101 10 [1,2,0,0,0,5,7,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step50892 : Forces 13 101 10 [1,2,9,0,0,5,7,8,0,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step166231 : Forces 13 101 12 [1,2,0,9,0,5,7,8,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166232 : Forces 13 101 12 [1,2,11,9,0,5,7,8,0,0,4,6] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step166233 : Forces 13 101 12 [1,2,0,9,11,5,7,8,0,0,4,6] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step166234 : Forces 13 101 12 [1,2,0,9,0,5,7,8,11,0,4,6] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e2d462649483c718838c2),(5,p 0x3262922d4822394824418820c2),(9,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166235 : Forces 13 101 12 [1,2,0,9,0,5,7,8,0,11,4,6] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101335 : Forces 13 101 11 [1,2,0,9,0,5,7,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step166231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166232⟩, True.intro⟩, step166233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166234⟩, step166235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50893 : Forces 13 101 10 [1,2,0,9,0,5,7,8,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101335
  decide +kernel

theorem step50894 : Forces 13 101 10 [1,2,0,0,9,5,7,8,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50895 : Forces 13 101 10 [1,2,0,0,0,5,7,8,9,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50896 : Forces 13 101 10 [1,2,0,0,0,5,7,8,0,9,4,6] [] Required := by
  refine priced 10003 [(667,p 0xc96940a49c4a4c44f24418820c2),(2000,p 0x4a523491c318818c2),(1333,p 0x2529162108)] ?_
  decide +kernel

theorem step22638 : Forces 13 101 9 [1,2,0,0,0,5,7,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50892⟩, step50893⟩, step50894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50895⟩, step50896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50897 : Forces 13 101 10 [1,2,0,0,0,5,7,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50898 : Forces 13 101 10 [1,2,9,0,0,5,7,0,8,0,4,6] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step50899 : Forces 13 101 10 [1,2,0,9,0,5,7,0,8,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step166236 : Forces 13 101 12 [1,2,0,0,9,5,7,0,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166237 : Forces 13 101 12 [1,2,11,0,9,5,7,0,8,0,4,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166238 : Forces 13 101 12 [1,2,0,11,9,5,7,0,8,0,4,6] [] Required := by
  refine priced 10005 [(200,p 0xc98a499310718830b4144a083c718838c2),(67,p 0xc98a497290712830941442083c718838c2),(1000,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step166239 : Forces 13 101 12 [1,2,0,0,9,5,7,11,8,0,4,6] [] Required := by
  refine priced 6 [(1,p 0xc98a48d24418820c2)] ?_
  decide +kernel

theorem step166240 : Forces 13 101 12 [1,2,0,0,9,5,7,0,8,11,4,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step101336 : Forces 13 101 11 [1,2,0,0,9,5,7,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step166236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166237⟩, step166238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166239⟩, True.intro⟩, step166240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50900 : Forces 13 101 10 [1,2,0,0,9,5,7,0,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101336
  decide +kernel

theorem step50901 : Forces 13 101 10 [1,2,0,0,0,5,7,9,8,0,4,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50902 : Forces 13 101 10 [1,2,0,0,0,5,7,0,8,9,4,6] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step22639 : Forces 13 101 9 [1,2,0,0,0,5,7,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step50897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50898⟩, step50899⟩, step50900⟩, True.intro⟩, True.intro⟩, step50901⟩, True.intro⟩, step50902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22640 : Forces 13 101 9 [1,2,0,0,0,5,7,0,0,8,4,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step10569 : Forces 13 101 8 [1,2,0,0,0,5,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22635⟩, step22636⟩, step22637⟩, True.intro⟩, True.intro⟩, step22638⟩, step22639⟩, step22640⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
