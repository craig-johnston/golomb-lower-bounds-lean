import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12010 : Forces 13 101 8 [1,4,0,6,0,2,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step12011 : Forces 13 101 8 [1,4,7,6,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 9998 [(86,p 0xcb2caa992731120a40e51872883942),(173,p 0x32cb2aa649cc3c62903146),(172,p 0x1965955320e61e3148),(172,p 0x1965755320e61e3148),(345,p 0x1965555120e61a3148),(345,p 0x196554d120e61a3148),(948,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step12012 : Forces 13 101 8 [1,4,0,6,7,2,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(152,p 0xcb2cb2a94730939441c834618830c2),(681,p 0xcb2caa992730839441c834618830c2),(606,p 0x32caa89e39cc),(1137,p 0x32aa64210)] ?_
  decide +kernel

theorem step12013 : Forces 13 101 8 [1,4,0,6,0,2,7,0,0,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2caa4a0e25061e394824418820c2),(667,p 0xcb2aa6420e21061e394824418820c2),(333,p 0x64a5284210)] ?_
  decide +kernel

theorem step26437 : Forces 13 101 9 [1,4,0,6,0,2,0,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26438 : Forces 13 101 9 [1,4,8,6,0,2,0,7,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26439 : Forces 13 101 9 [1,4,0,6,8,2,0,7,0,0,0,3] [] Required := by
  refine priced 9997 [(649,p 0x65964c4a0a94730939441c83c618830c2),(130,p 0x65964a4a0890730839439c834618830c2)] ?_
  decide +kernel

theorem step26440 : Forces 13 101 9 [1,4,0,6,0,2,8,7,0,0,0,3] [] Required := by
  refine priced 9996 [(256,p 0x65964c4a0624e31262649483c718838c2),(577,p 0x6595ca4a04a4e25261e314824418820c2),(449,p 0x1965525281e314824418820c2),(897,p 0x2e5294)] ?_
  decide +kernel

theorem step26441 : Forces 13 101 9 [1,4,0,6,0,2,0,7,8,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step57779 : Forces 13 101 10 [1,4,0,6,0,2,0,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57780 : Forces 13 101 10 [1,4,9,6,0,2,0,7,0,8,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57781 : Forces 13 101 10 [1,4,0,6,9,2,0,7,0,8,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step57782 : Forces 13 101 10 [1,4,0,6,0,2,9,7,0,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(417,p 0x19316a2a525025271e314824418820c2),(417,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step57783 : Forces 13 101 10 [1,4,0,6,0,2,0,7,9,8,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110057 : Forces 13 101 11 [1,4,0,6,0,2,0,7,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110058 : Forces 13 101 11 [1,4,10,6,0,2,0,7,0,8,9,3] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step110059 : Forces 13 101 11 [1,4,0,6,10,2,0,7,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110060 : Forces 13 101 11 [1,4,0,6,0,2,10,7,0,8,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110061 : Forces 13 101 11 [1,4,0,6,0,2,0,7,10,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57784 : Forces 13 101 10 [1,4,0,6,0,2,0,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step110057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110058⟩, True.intro⟩, step110059⟩, True.intro⟩, step110060⟩, True.intro⟩, step110061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26442 : Forces 13 101 9 [1,4,0,6,0,2,0,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step57779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57780⟩, True.intro⟩, step57781⟩, True.intro⟩, step57782⟩, True.intro⟩, step57783⟩, True.intro⟩, step57784⟩, True.intro⟩
  decide +kernel

theorem step57785 : Forces 13 101 10 [1,4,0,6,0,2,0,7,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57786 : Forces 13 101 10 [1,4,9,6,0,2,0,7,0,0,8,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step57787 : Forces 13 101 10 [1,4,0,6,9,2,0,7,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57788 : Forces 13 101 10 [1,4,0,6,0,2,9,7,0,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step110062 : Forces 13 101 11 [1,4,0,6,0,2,0,7,9,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110063 : Forces 13 101 11 [1,4,10,6,0,2,0,7,9,0,8,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step110064 : Forces 13 101 11 [1,4,0,6,10,2,0,7,9,0,8,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step110065 : Forces 13 101 11 [1,4,0,6,0,2,10,7,9,0,8,3] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step110066 : Forces 13 101 11 [1,4,0,6,0,2,0,7,9,10,8,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step57789 : Forces 13 101 10 [1,4,0,6,0,2,0,7,9,0,8,3] [] Required := by
  refine splitGap ?_ step110062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110063⟩, True.intro⟩, step110064⟩, True.intro⟩, step110065⟩, True.intro⟩, True.intro⟩, step110066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110067 : Forces 13 101 11 [1,4,0,6,0,2,0,7,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110068 : Forces 13 101 11 [1,4,10,6,0,2,0,7,0,9,8,3] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step110069 : Forces 13 101 11 [1,4,0,6,10,2,0,7,0,9,8,3] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0992730839441c834618830c2),(417,p 0x25291e39cc),(833,p 0x94a439ce),(417,p 0x4a52)] ?_
  decide +kernel

theorem step110070 : Forces 13 101 11 [1,4,0,6,0,2,10,7,0,9,8,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step110071 : Forces 13 101 11 [1,4,0,6,0,2,0,7,10,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57790 : Forces 13 101 10 [1,4,0,6,0,2,0,7,0,9,8,3] [] Required := by
  refine splitGap ?_ step110067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110068⟩, True.intro⟩, step110069⟩, True.intro⟩, step110070⟩, True.intro⟩, step110071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26443 : Forces 13 101 9 [1,4,0,6,0,2,0,7,0,0,8,3] [] Required := by
  refine splitGap ?_ step57785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57786⟩, True.intro⟩, step57787⟩, True.intro⟩, step57788⟩, True.intro⟩, step57789⟩, step57790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12014 : Forces 13 101 8 [1,4,0,6,0,2,0,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step26437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26438⟩, True.intro⟩, step26439⟩, True.intro⟩, step26440⟩, True.intro⟩, step26441⟩, step26442⟩, step26443⟩, True.intro⟩
  decide +kernel

theorem step26444 : Forces 13 101 9 [1,4,0,6,0,2,0,0,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26445 : Forces 13 101 9 [1,4,8,6,0,2,0,0,7,0,0,3] [] Required := by
  refine priced 5000 [(190,p 0x659314932992730f18a40c51862883142),(63,p 0x1964c524aa641cc3c62902946),(380,p 0xcb262924d320e61e3148),(63,p 0xcb262924d120e61a3148),(190,p 0xc94a513448398314a)] ?_
  decide +kernel

theorem step26446 : Forces 13 101 9 [1,4,0,6,8,2,0,0,7,0,0,3] [] Required := by
  refine priced 10002 [(213,p 0x659314932c98730a39451c83c718838c2),(567,p 0x65931492e992730839439c834618830c2),(1631,p 0x325294),(213,p 0x2e5294)] ?_
  decide +kernel

theorem step26447 : Forces 13 101 9 [1,4,0,6,0,2,8,0,7,0,0,3] [] Required := by
  refine priced 9997 [(270,p 0x6593149325a0e29062641483c618830c2),(271,p 0x65931492a4a0e25061e394824418820c2),(810,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step26448 : Forces 13 101 9 [1,4,0,6,0,2,0,8,7,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step26449 : Forces 13 101 9 [1,4,0,6,0,2,0,0,7,8,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d265528e622394834618830c2),(416,p 0x64c5a862d255324e61e394824418820c2),(417,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step57791 : Forces 13 101 10 [1,4,0,6,0,2,0,0,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57792 : Forces 13 101 10 [1,4,9,6,0,2,0,0,7,0,8,3] [] Required := by
  refine priced 10003 [(385,p 0x1931493299273111ca40c51862883142),(384,p 0x325a924d120e61a3148),(1154,p 0x3252924d120e61a2948)] ?_
  decide +kernel

theorem step57793 : Forces 13 101 10 [1,4,0,6,9,2,0,0,7,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57794 : Forces 13 101 10 [1,4,0,6,0,2,9,0,7,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step110072 : Forces 13 101 11 [1,4,0,6,0,2,0,9,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110073 : Forces 13 101 11 [1,4,10,6,0,2,0,9,7,0,8,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step110074 : Forces 13 101 11 [1,4,0,6,10,2,0,9,7,0,8,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step110075 : Forces 13 101 11 [1,4,0,6,0,2,10,9,7,0,8,3] [] Required := by
  refine priced 13 [(1,p 0x3262922d482239482c418820c2),(1,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step110076 : Forces 13 101 11 [1,4,0,6,0,2,0,9,7,10,8,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step57795 : Forces 13 101 10 [1,4,0,6,0,2,0,9,7,0,8,3] [] Required := by
  refine splitGap ?_ step110072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110073⟩, True.intro⟩, step110074⟩, True.intro⟩, step110075⟩, True.intro⟩, True.intro⟩, step110076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110077 : Forces 13 101 11 [1,4,0,6,0,2,0,0,7,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110078 : Forces 13 101 11 [1,4,10,6,0,2,0,0,7,9,8,3] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step110079 : Forces 13 101 11 [1,4,0,6,10,2,0,0,7,9,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step110080 : Forces 13 101 11 [1,4,0,6,0,2,10,0,7,9,8,3] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step110081 : Forces 13 101 11 [1,4,0,6,0,2,0,10,7,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57796 : Forces 13 101 10 [1,4,0,6,0,2,0,0,7,9,8,3] [] Required := by
  refine splitGap ?_ step110077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110078⟩, True.intro⟩, step110079⟩, True.intro⟩, step110080⟩, step110081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26450 : Forces 13 101 9 [1,4,0,6,0,2,0,0,7,0,8,3] [] Required := by
  refine splitGap ?_ step57791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57792⟩, True.intro⟩, step57793⟩, True.intro⟩, step57794⟩, step57795⟩, True.intro⟩, step57796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12015 : Forces 13 101 8 [1,4,0,6,0,2,0,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step26444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26445⟩, True.intro⟩, step26446⟩, True.intro⟩, step26447⟩, step26448⟩, True.intro⟩, step26449⟩, step26450⟩, True.intro⟩
  decide +kernel

theorem step26451 : Forces 13 101 9 [1,4,0,6,0,2,0,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26452 : Forces 13 101 9 [1,4,8,6,0,2,0,0,0,7,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step26453 : Forces 13 101 9 [1,4,0,6,8,2,0,0,0,7,0,3] [] Required := by
  refine priced 10006 [(79,p 0x64c5a8cb2c96730a39449c83c718838c2),(735,p 0x64c5a8cb2992730839439c834618830c2),(866,p 0x192d6a2689e39cc),(289,p 0x316b264210),(78,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step57797 : Forces 13 101 10 [1,4,0,6,0,2,8,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step57798 : Forces 13 101 10 [1,4,9,6,0,2,8,0,0,7,0,3] [] Required := by
  refine priced 9998 [(45,p 0x3262d46592d0716831320a40e51862883142),(128,p 0x3262d46592d0716831120a40c51862883142),(45,p 0x3262d465929071483111ca40c51862883142),(21,p 0xc98b51964841c420c4472903146),(12,p 0x64c5a8cb2420e2106223148),(145,p 0x64c5a8cb2420e21061e3148),(160,p 0x64c5a8caa420e21061e3148),(780,p 0x64c5a8baa420e21061e3148),(20,p 0x64c5a8ba6420e21061e3148),(140,p 0x64c5a8ba2420e21061e3148),(66,p 0x19316a268908388418314a),(140,p 0x3262d44c8420314a)] ?_
  decide +kernel

theorem step57799 : Forces 13 101 10 [1,4,0,6,9,2,8,0,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d4659310716830a41442083c718838c2),(83,p 0x19316a32a928388418420a34618830c2),(500,p 0x64c5a8aa6420e1c318818c2),(417,p 0x19316a2a42101c318818c2)] ?_
  decide +kernel

theorem step57800 : Forces 13 101 10 [1,4,0,6,0,2,8,9,0,7,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(417,p 0x19316a2a525025271e314824418820c2),(417,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step57801 : Forces 13 101 10 [1,4,0,6,0,2,8,0,9,7,0,3] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step176978 : Forces 13 101 12 [1,4,0,6,0,2,8,0,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step176979 : Forces 13 101 12 [1,4,11,6,0,2,8,0,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step176980 : Forces 13 101 12 [1,4,0,6,11,2,8,0,0,7,9,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step176981 : Forces 13 101 12 [1,4,0,6,0,2,8,11,0,7,9,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176982 : Forces 13 101 12 [1,4,0,6,0,2,8,0,11,7,9,3] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e250622394824418820c2),(333,p 0x264a0e21061e394824418820c2),(333,p 0x264a0e21061e314824418820c2),(334,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step110082 : Forces 13 101 11 [1,4,0,6,0,2,8,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step176978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176979⟩, True.intro⟩, step176980⟩, True.intro⟩, True.intro⟩, step176981⟩, step176982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57802 : Forces 13 101 10 [1,4,0,6,0,2,8,0,0,7,9,3] [] Required := by
  refine advance 5 7 ?_ step110082
  decide +kernel

theorem step26454 : Forces 13 101 9 [1,4,0,6,0,2,8,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step57797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57798⟩, True.intro⟩, step57799⟩, True.intro⟩, True.intro⟩, step57800⟩, step57801⟩, True.intro⟩, step57802⟩, True.intro⟩
  decide +kernel

theorem step57803 : Forces 13 101 10 [1,4,0,6,0,2,0,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57804 : Forces 13 101 10 [1,4,9,6,0,2,0,8,0,7,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57805 : Forces 13 101 10 [1,4,0,6,9,2,0,8,0,7,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110083 : Forces 13 101 11 [1,4,0,6,0,2,9,8,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step110084 : Forces 13 101 11 [1,4,10,6,0,2,9,8,0,7,0,3] [] Required := by
  refine priced 9998 [(45,p 0x19316a3262502d2716931320a40e51862883142),(128,p 0x19316a3262502d2716931120a40c51862883142),(45,p 0x19316a32625029271493111ca40c51862883142),(21,p 0x19316a3262504472903146),(12,p 0xc98b5193128223148),(145,p 0xc98b51931281e3148),(160,p 0xc98b51929281e3148),(780,p 0xc98b51729281e3148),(20,p 0xc98b51725281e3148),(140,p 0x3262d42d291e3148),(206,p 0xc98b5094a4314a)] ?_
  decide +kernel

theorem step110085 : Forces 13 101 11 [1,4,0,6,10,2,9,8,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step110086 : Forces 13 101 11 [1,4,0,6,0,2,9,8,10,7,0,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step110087 : Forces 13 101 11 [1,4,0,6,0,2,9,8,0,7,10,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step57806 : Forces 13 101 10 [1,4,0,6,0,2,9,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step110083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110084⟩, True.intro⟩, step110085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110086⟩, True.intro⟩, step110087⟩, True.intro⟩
  decide +kernel

theorem step57807 : Forces 13 101 10 [1,4,0,6,0,2,0,8,9,7,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110088 : Forces 13 101 11 [1,4,0,6,0,2,0,8,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110089 : Forces 13 101 11 [1,4,10,6,0,2,0,8,0,7,9,3] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step110090 : Forces 13 101 11 [1,4,0,6,10,2,0,8,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110091 : Forces 13 101 11 [1,4,0,6,0,2,10,8,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110092 : Forces 13 101 11 [1,4,0,6,0,2,0,8,10,7,9,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step57808 : Forces 13 101 10 [1,4,0,6,0,2,0,8,0,7,9,3] [] Required := by
  refine splitGap ?_ step110088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110089⟩, True.intro⟩, step110090⟩, True.intro⟩, step110091⟩, True.intro⟩, step110092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26455 : Forces 13 101 9 [1,4,0,6,0,2,0,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step57803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57804⟩, True.intro⟩, step57805⟩, True.intro⟩, step57806⟩, True.intro⟩, step57807⟩, True.intro⟩, step57808⟩, True.intro⟩
  decide +kernel

theorem step26456 : Forces 13 101 9 [1,4,0,6,0,2,0,0,8,7,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d265528e622394834618830c2),(416,p 0x64c5a862d255324e61e394824418820c2),(417,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step57809 : Forces 13 101 10 [1,4,0,6,0,2,0,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57810 : Forces 13 101 10 [1,4,9,6,0,2,0,0,0,7,8,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step57811 : Forces 13 101 10 [1,4,0,6,9,2,0,0,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57812 : Forces 13 101 10 [1,4,0,6,0,2,9,0,0,7,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step110093 : Forces 13 101 11 [1,4,0,6,0,2,0,9,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110094 : Forces 13 101 11 [1,4,10,6,0,2,0,9,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110095 : Forces 13 101 11 [1,4,0,6,10,2,0,9,0,7,8,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step354861 : Forces 13 101 14 [1,4,0,6,0,2,10,9,0,7,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354862 : Forces 13 101 14 [1,4,13,6,0,2,10,9,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step354863 : Forces 13 101 14 [1,4,0,6,13,2,10,9,0,7,8,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step354864 : Forces 13 101 14 [1,4,0,6,0,2,10,9,13,7,8,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step264884 : Forces 13 101 13 [1,4,0,6,0,2,10,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step354861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354862⟩, True.intro⟩, step354863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176983 : Forces 13 101 12 [1,4,0,6,0,2,10,9,0,7,8,3] [] Required := by
  refine advance 5 7 ?_ step264884
  decide +kernel

theorem step110096 : Forces 13 101 11 [1,4,0,6,0,2,10,9,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step176983
  decide +kernel

theorem step264885 : Forces 13 101 13 [1,4,0,6,0,2,0,9,10,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264886 : Forces 13 101 13 [1,4,12,6,0,2,0,9,10,7,8,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step264887 : Forces 13 101 13 [1,4,0,6,12,2,0,9,10,7,8,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step264888 : Forces 13 101 13 [1,4,0,6,0,2,12,9,10,7,8,3] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step176984 : Forces 13 101 12 [1,4,0,6,0,2,0,9,10,7,8,3] [] Required := by
  refine splitGap ?_ step264885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264886⟩, True.intro⟩, step264887⟩, True.intro⟩, step264888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110097 : Forces 13 101 11 [1,4,0,6,0,2,0,9,10,7,8,3] [] Required := by
  refine advance 10 12 ?_ step176984
  decide +kernel

theorem step57813 : Forces 13 101 10 [1,4,0,6,0,2,0,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step110093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110094⟩, True.intro⟩, step110095⟩, True.intro⟩, step110096⟩, True.intro⟩, step110097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110098 : Forces 13 101 11 [1,4,0,6,0,2,0,0,9,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110099 : Forces 13 101 11 [1,4,10,6,0,2,0,0,9,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110100 : Forces 13 101 11 [1,4,0,6,10,2,0,0,9,7,8,3] [] Required := by
  refine collision 3 6 9 12 18 ?_
  decide +kernel

theorem step110101 : Forces 13 101 11 [1,4,0,6,0,2,10,0,9,7,8,3] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step110102 : Forces 13 101 11 [1,4,0,6,0,2,0,10,9,7,8,3] [] Required := by
  refine priced 10003 [(556,p 0x1324e61e394824418820c2),(1111,p 0x1120e61e314824418820c2),(1111,p 0x294a)] ?_
  decide +kernel

theorem step57814 : Forces 13 101 10 [1,4,0,6,0,2,0,0,9,7,8,3] [] Required := by
  refine splitGap ?_ step110098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110099⟩, True.intro⟩, step110100⟩, True.intro⟩, step110101⟩, step110102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26457 : Forces 13 101 9 [1,4,0,6,0,2,0,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step57809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57810⟩, True.intro⟩, step57811⟩, True.intro⟩, step57812⟩, step57813⟩, step57814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12016 : Forces 13 101 8 [1,4,0,6,0,2,0,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step26451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26452⟩, True.intro⟩, step26453⟩, True.intro⟩, step26454⟩, step26455⟩, step26456⟩, True.intro⟩, step26457⟩, True.intro⟩
  decide +kernel

end Pure13L101
