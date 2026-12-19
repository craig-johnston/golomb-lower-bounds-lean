import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26484 : Forces 13 101 9 [1,4,0,0,7,2,0,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26485 : Forces 13 101 9 [1,4,8,0,7,2,0,6,0,0,0,3] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a92730939488e41862083102),(133,p 0x1955325282239cc),(800,p 0x6554c94a039ce),(133,p 0x195494a439ce),(1267,p 0x325294)] ?_
  decide +kernel

theorem step26486 : Forces 13 101 9 [1,4,0,8,7,2,0,6,0,0,0,3] [] Required := by
  refine priced 9997 [(649,p 0x65964c4a0a94730939441c83c618830c2),(130,p 0x65964a4a0890730839439c834618830c2)] ?_
  decide +kernel

theorem step26487 : Forces 13 101 9 [1,4,0,0,7,2,8,6,0,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x65964c4a0624e312618929344818840c2),(29,p 0x65964c4a0624e312612929344818840c2),(86,p 0x65964c4a0624e312612928f3c718838c2),(891,p 0x19659252812938d24418820c2),(431,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step26488 : Forces 13 101 9 [1,4,0,0,7,2,0,6,8,0,0,3] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314918a41324e610728d24318818c2),(238,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step26489 : Forces 13 101 9 [1,4,0,0,7,2,0,6,0,8,0,3] [] Required := by
  refine priced 9999 [(143,p 0x64c5a8c98941528e612729134618830c2),(428,p 0x64c5a8c98941528e612728f34618830c2),(143,p 0x64c5a8c98941524e612728f34618830c2),(286,p 0x64c5a8a92941120e60e728b1c318818c2),(571,p 0xb5ac18c6),(2572,p 0x5ad6)] ?_
  decide +kernel

theorem step110150 : Forces 13 101 11 [1,4,0,0,7,2,0,6,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264993 : Forces 13 101 13 [1,4,10,0,7,2,0,6,0,0,8,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264994 : Forces 13 101 13 [1,4,10,12,7,2,0,6,0,0,8,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step264995 : Forces 13 101 13 [1,4,10,0,7,2,12,6,0,0,8,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step264996 : Forces 13 101 13 [1,4,10,0,7,2,0,6,12,0,8,3] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520992730939478c41862083102),(2308,p 0xa52839ce)] ?_
  decide +kernel

theorem step354931 : Forces 13 101 14 [1,4,10,0,7,2,0,6,0,12,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step354932 : Forces 13 101 14 [1,4,10,13,7,2,0,6,0,12,8,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step354933 : Forces 13 101 14 [1,4,10,0,7,2,13,6,0,12,8,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step354934 : Forces 13 101 14 [1,4,10,0,7,2,0,6,13,12,8,3] [] Required := by
  refine priced 9998 [(769,p 0xa92730939478c41862083102),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step264997 : Forces 13 101 13 [1,4,10,0,7,2,0,6,0,12,8,3] [] Required := by
  refine splitGap ?_ step354931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354932⟩, True.intro⟩, True.intro⟩, step354933⟩, True.intro⟩, step354934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177064 : Forces 13 101 12 [1,4,10,0,7,2,0,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step264993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264994⟩, True.intro⟩, True.intro⟩, step264995⟩, True.intro⟩, step264996⟩, step264997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110151 : Forces 13 101 11 [1,4,10,0,7,2,0,6,0,0,8,3] [] Required := by
  refine advance 10 12 ?_ step177064
  decide +kernel

theorem step110152 : Forces 13 101 11 [1,4,0,10,7,2,0,6,0,0,8,3] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(417,p 0x1725291e39cc),(417,p 0x5c94a439ce),(416,p 0x5494a439ce),(417,p 0x2a4a52)] ?_
  decide +kernel

theorem step110153 : Forces 13 101 11 [1,4,0,0,7,2,10,6,0,0,8,3] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step110154 : Forces 13 101 11 [1,4,0,0,7,2,0,6,10,0,8,3] [] Required := by
  refine priced 10000 [(714,p 0x19314918a41528e612728f34618830c2),(179,p 0x19314916a41324e610728d24318818c2),(714,p 0xa52818c6)] ?_
  decide +kernel

theorem step264998 : Forces 13 101 13 [1,4,0,0,7,2,0,6,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step354935 : Forces 13 101 14 [1,4,12,0,7,2,0,6,0,10,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step354936 : Forces 13 101 14 [1,4,12,13,7,2,0,6,0,10,8,3] [] Required := by
  refine priced 5001 [(435,p 0x64c4a0992730839439c8),(217,p 0x2a4a5044839839ca)] ?_
  decide +kernel

theorem step354937 : Forces 13 101 14 [1,4,12,0,7,2,13,6,0,10,8,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step406828 : Forces 13 101 15 [1,4,12,0,7,2,0,6,13,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406829 : Forces 13 101 15 [1,4,12,14,7,2,0,6,13,10,8,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step406830 : Forces 13 101 15 [1,4,12,0,7,2,14,6,13,10,8,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step354938 : Forces 13 101 14 [1,4,12,0,7,2,0,6,13,10,8,3] [] Required := by
  refine splitGap ?_ step406828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406829⟩, True.intro⟩, True.intro⟩, step406830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264999 : Forces 13 101 13 [1,4,12,0,7,2,0,6,0,10,8,3] [] Required := by
  refine splitGap ?_ step354935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354936⟩, True.intro⟩, True.intro⟩, step354937⟩, True.intro⟩, step354938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265000 : Forces 13 101 13 [1,4,0,12,7,2,0,6,0,10,8,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step265001 : Forces 13 101 13 [1,4,0,0,7,2,12,6,0,10,8,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step265002 : Forces 13 101 13 [1,4,0,0,7,2,0,6,12,10,8,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step177065 : Forces 13 101 12 [1,4,0,0,7,2,0,6,0,10,8,3] [] Required := by
  refine splitGap ?_ step264998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264999⟩, step265000⟩, True.intro⟩, True.intro⟩, step265001⟩, True.intro⟩, step265002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110155 : Forces 13 101 11 [1,4,0,0,7,2,0,6,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step177065
  decide +kernel

theorem step57892 : Forces 13 101 10 [1,4,0,0,7,2,0,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step110150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110151⟩, step110152⟩, True.intro⟩, True.intro⟩, step110153⟩, True.intro⟩, step110154⟩, step110155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26490 : Forces 13 101 9 [1,4,0,0,7,2,0,6,0,0,8,3] [] Required := by
  refine advance 4 6 ?_ step57892
  decide +kernel

theorem step12037 : Forces 13 101 8 [1,4,0,0,7,2,0,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step26484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26485⟩, step26486⟩, True.intro⟩, True.intro⟩, step26487⟩, True.intro⟩, step26488⟩, step26489⟩, step26490⟩, True.intro⟩
  decide +kernel

theorem step12038 : Forces 13 101 8 [1,4,0,0,0,2,7,6,0,0,0,3] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step26491 : Forces 13 101 9 [1,4,0,0,0,2,0,6,7,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26492 : Forces 13 101 9 [1,4,8,0,0,2,0,6,7,0,0,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step26493 : Forces 13 101 9 [1,4,0,8,0,2,0,6,7,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step26494 : Forces 13 101 9 [1,4,0,0,8,2,0,6,7,0,0,3] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314918a41324e610728d24318818c2),(238,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step26495 : Forces 13 101 9 [1,4,0,0,0,2,8,6,7,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step26496 : Forces 13 101 9 [1,4,0,0,0,2,0,6,7,8,0,3] [] Required := by
  refine priced 42 [(2,p 0x64c5a862d231682a51cc4cd34618830c2),(1,p 0x64c5a862d231682649cc44d24418820c2),(2,p 0x3262d431692641cc3cd24418820c2)] ?_
  decide +kernel

theorem step57893 : Forces 13 101 10 [1,4,0,0,0,2,0,6,7,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57894 : Forces 13 101 10 [1,4,9,0,0,2,0,6,7,0,8,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step110156 : Forces 13 101 11 [1,4,0,9,0,2,0,6,7,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110157 : Forces 13 101 11 [1,4,10,9,0,2,0,6,7,0,8,3] [] Required := by
  refine priced 10002 [(476,p 0xc98a48c52099273111ca40c51862883142),(953,p 0x192d4914a41324e61a3148)] ?_
  decide +kernel

theorem step110158 : Forces 13 101 11 [1,4,0,9,10,2,0,6,7,0,8,3] [] Required := by
  refine priced 10000 [(714,p 0xc98a48c520a94730939439c834618830c2),(179,p 0x64c5245a904c939841ca24318818c2),(714,p 0xa52818c6)] ?_
  decide +kernel

theorem step110159 : Forces 13 101 11 [1,4,0,9,0,2,10,6,7,0,8,3] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step110160 : Forces 13 101 11 [1,4,0,9,0,2,0,6,7,10,8,3] [] Required := by
  refine priced 10003 [(556,p 0x1324e61e394824418820c2),(1111,p 0x1120e61e314824418820c2),(1111,p 0x294a)] ?_
  decide +kernel

theorem step57895 : Forces 13 101 10 [1,4,0,9,0,2,0,6,7,0,8,3] [] Required := by
  refine splitGap ?_ step110156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110157⟩, True.intro⟩, step110158⟩, True.intro⟩, step110159⟩, True.intro⟩, True.intro⟩, step110160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57896 : Forces 13 101 10 [1,4,0,0,9,2,0,6,7,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57897 : Forces 13 101 10 [1,4,0,0,0,2,9,6,7,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57898 : Forces 13 101 10 [1,4,0,0,0,2,0,6,7,9,8,3] [] Required := by
  refine priced 99 [(12,p 0x2641cc3cd24418820c2),(3,p 0x2241cc3cd1c318818c2),(6,p 0x1e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26497 : Forces 13 101 9 [1,4,0,0,0,2,0,6,7,0,8,3] [] Required := by
  refine splitGap ?_ step57893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57894⟩, step57895⟩, step57896⟩, True.intro⟩, step57897⟩, True.intro⟩, True.intro⟩, step57898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12039 : Forces 13 101 8 [1,4,0,0,0,2,0,6,7,0,0,3] [] Required := by
  refine splitGap ?_ step26491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26492⟩, step26493⟩, step26494⟩, True.intro⟩, step26495⟩, True.intro⟩, True.intro⟩, step26496⟩, step26497⟩, True.intro⟩
  decide +kernel

theorem step26498 : Forces 13 101 9 [1,4,0,0,0,2,0,6,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57899 : Forces 13 101 10 [1,4,8,0,0,2,0,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step57900 : Forces 13 101 10 [1,4,8,9,0,2,0,6,0,7,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step110161 : Forces 13 101 11 [1,4,8,0,9,2,0,6,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step110162 : Forces 13 101 11 [1,4,8,10,9,2,0,6,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step110163 : Forces 13 101 11 [1,4,8,0,9,2,10,6,0,7,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step110164 : Forces 13 101 11 [1,4,8,0,9,2,0,6,10,7,0,3] [] Required := by
  refine priced 9998 [(738,p 0x19316a18b48c5a0a92730839468c41862083102),(671,p 0x64c5a889073073942108),(470,p 0x64b5a82108)] ?_
  decide +kernel

theorem step110165 : Forces 13 101 11 [1,4,8,0,9,2,0,6,0,7,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step57901 : Forces 13 101 10 [1,4,8,0,9,2,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step110161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110162⟩, True.intro⟩, True.intro⟩, step110163⟩, True.intro⟩, step110164⟩, True.intro⟩, step110165⟩, True.intro⟩
  decide +kernel

theorem step57902 : Forces 13 101 10 [1,4,8,0,0,2,9,6,0,7,0,3] [] Required := by
  refine priced 10003 [(345,p 0x3262d464c4a05a4e29262689041872083902),(1724,p 0x3262d45494a06922106)] ?_
  decide +kernel

theorem step57903 : Forces 13 101 10 [1,4,8,0,0,2,0,6,9,7,0,3] [] Required := by
  refine priced 25 [(1,p 0x3262d4316918b41528e62668c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0xc96b50f1ce61a2108)] ?_
  decide +kernel

theorem step57904 : Forces 13 101 10 [1,4,8,0,0,2,0,6,0,7,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step26499 : Forces 13 101 9 [1,4,8,0,0,2,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step57899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57900⟩, step57901⟩, True.intro⟩, step57902⟩, True.intro⟩, step57903⟩, True.intro⟩, step57904⟩, True.intro⟩
  decide +kernel

theorem step57905 : Forces 13 101 10 [1,4,0,8,0,2,0,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57906 : Forces 13 101 10 [1,4,9,8,0,2,0,6,0,7,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57907 : Forces 13 101 10 [1,4,0,8,9,2,0,6,0,7,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110166 : Forces 13 101 11 [1,4,0,8,0,2,9,6,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step110167 : Forces 13 101 11 [1,4,10,8,0,2,9,6,0,7,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step110168 : Forces 13 101 11 [1,4,0,8,10,2,9,6,0,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step110169 : Forces 13 101 11 [1,4,0,8,0,2,9,6,10,7,0,3] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step110170 : Forces 13 101 11 [1,4,0,8,0,2,9,6,0,7,10,3] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step57908 : Forces 13 101 10 [1,4,0,8,0,2,9,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step110166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110167⟩, True.intro⟩, step110168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110169⟩, True.intro⟩, step110170⟩, True.intro⟩
  decide +kernel

theorem step57909 : Forces 13 101 10 [1,4,0,8,0,2,0,6,9,7,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110171 : Forces 13 101 11 [1,4,0,8,0,2,0,6,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110172 : Forces 13 101 11 [1,4,10,8,0,2,0,6,0,7,9,3] [] Required := by
  refine priced 10000 [(714,p 0x1931282241cc4462903146),(1429,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step110173 : Forces 13 101 11 [1,4,0,8,10,2,0,6,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110174 : Forces 13 101 11 [1,4,0,8,0,2,10,6,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110175 : Forces 13 101 11 [1,4,0,8,0,2,0,6,10,7,9,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step57910 : Forces 13 101 10 [1,4,0,8,0,2,0,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step110171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110172⟩, True.intro⟩, step110173⟩, True.intro⟩, step110174⟩, True.intro⟩, step110175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26500 : Forces 13 101 9 [1,4,0,8,0,2,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step57905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57906⟩, True.intro⟩, step57907⟩, True.intro⟩, step57908⟩, True.intro⟩, step57909⟩, True.intro⟩, step57910⟩, True.intro⟩
  decide +kernel

theorem step57911 : Forces 13 101 10 [1,4,0,0,8,2,0,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step57912 : Forces 13 101 10 [1,4,9,0,8,2,0,6,0,7,0,3] [] Required := by
  refine priced 9998 [(595,p 0x3262d464c4a0a94730939488c41862083102),(119,p 0x3262d464c4a0a94730939468c41862083102),(238,p 0x19316a2a4a504483982108),(3334,p 0x5ad6)] ?_
  decide +kernel

theorem step57913 : Forces 13 101 10 [1,4,0,9,8,2,0,6,0,7,0,3] [] Required := by
  refine priced 5001 [(345,p 0x3262d464c4a0a94730939439c834618830c2),(172,p 0x19316a2a4a5044839839ca1c318818c2),(345,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step57914 : Forces 13 101 10 [1,4,0,0,8,2,9,6,0,7,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step57915 : Forces 13 101 10 [1,4,0,0,8,2,0,6,9,7,0,3] [] Required := by
  refine priced 10002 [(580,p 0x3262d4316918b41528e612728f34618830c2),(145,p 0x19316a18b49120e60e728d1c318818c2),(579,p 0xc98b50f1ce60e728d1c318818c2),(290,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177066 : Forces 13 101 12 [1,4,0,0,8,2,0,6,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177067 : Forces 13 101 12 [1,4,11,0,8,2,0,6,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177068 : Forces 13 101 12 [1,4,0,11,8,2,0,6,0,7,9,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177069 : Forces 13 101 12 [1,4,0,0,8,2,11,6,0,7,9,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step354939 : Forces 13 101 14 [1,4,0,0,8,2,0,6,11,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354940 : Forces 13 101 14 [1,4,13,0,8,2,0,6,11,7,9,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step354941 : Forces 13 101 14 [1,4,0,13,8,2,0,6,11,7,9,3] [] Required := by
  refine priced 125 [(8,p 0xa94730939441c834618830c2),(2,p 0x990730839439c834618830c2),(1,p 0x44839839ca24418818c2)] ?_
  decide +kernel

theorem step354942 : Forces 13 101 14 [1,4,0,0,8,2,13,6,11,7,9,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step265003 : Forces 13 101 13 [1,4,0,0,8,2,0,6,11,7,9,3] [] Required := by
  refine splitGap ?_ step354939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354940⟩, step354941⟩, True.intro⟩, True.intro⟩, step354942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177070 : Forces 13 101 12 [1,4,0,0,8,2,0,6,11,7,9,3] [] Required := by
  refine advance 10 12 ?_ step265003
  decide +kernel

theorem step110176 : Forces 13 101 11 [1,4,0,0,8,2,0,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step177066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177067⟩, step177068⟩, True.intro⟩, True.intro⟩, step177069⟩, True.intro⟩, step177070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57916 : Forces 13 101 10 [1,4,0,0,8,2,0,6,0,7,9,3] [] Required := by
  refine advance 4 6 ?_ step110176
  decide +kernel

theorem step26501 : Forces 13 101 9 [1,4,0,0,8,2,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step57911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57912⟩, step57913⟩, True.intro⟩, True.intro⟩, step57914⟩, True.intro⟩, step57915⟩, True.intro⟩, step57916⟩, True.intro⟩
  decide +kernel

theorem step26502 : Forces 13 101 9 [1,4,0,0,0,2,8,6,0,7,0,3] [] Required := by
  refine priced 10002 [(41,p 0x64c5a8c98940a49c524c44f24418820c2),(1143,p 0x64c5a8b94940949c4a4c44f24418820c2),(326,p 0x19316a2a4a5034924318818c2),(531,p 0x64c5a84a523491c318818c2),(530,p 0xb5ac2108)] ?_
  decide +kernel

theorem step26503 : Forces 13 101 9 [1,4,0,0,0,2,0,6,8,7,0,3] [] Required := by
  refine priced 42 [(2,p 0x64c5a862d231682a51cc4cd34618830c2),(1,p 0x64c5a862d231682649cc44d24418820c2),(2,p 0x3262d431692641cc3cd24418820c2)] ?_
  decide +kernel

theorem step57917 : Forces 13 101 10 [1,4,0,0,0,2,0,6,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110177 : Forces 13 101 11 [1,4,9,0,0,2,0,6,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step110178 : Forces 13 101 11 [1,4,9,10,0,2,0,6,0,7,8,3] [] Required := by
  refine priced 10000 [(714,p 0x1931282241cc4462903146),(1429,p 0xa92941120e61a2948)] ?_
  decide +kernel

theorem step110179 : Forces 13 101 11 [1,4,9,0,10,2,0,6,0,7,8,3] [] Required := by
  refine priced 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step110180 : Forces 13 101 11 [1,4,9,0,0,2,10,6,0,7,8,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step110181 : Forces 13 101 11 [1,4,9,0,0,2,0,6,10,7,8,3] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step57918 : Forces 13 101 10 [1,4,9,0,0,2,0,6,0,7,8,3] [] Required := by
  refine splitGap ?_ step110177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110178⟩, step110179⟩, True.intro⟩, step110180⟩, True.intro⟩, step110181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110182 : Forces 13 101 11 [1,4,0,9,0,2,0,6,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110183 : Forces 13 101 11 [1,4,10,9,0,2,0,6,0,7,8,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110184 : Forces 13 101 11 [1,4,0,9,10,2,0,6,0,7,8,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110185 : Forces 13 101 11 [1,4,0,9,0,2,10,6,0,7,8,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step110186 : Forces 13 101 11 [1,4,0,9,0,2,0,6,10,7,8,3] [] Required := by
  refine priced 10003 [(556,p 0x1324e61e394824418820c2),(1111,p 0x1120e61e314824418820c2),(1111,p 0x294a)] ?_
  decide +kernel

theorem step57919 : Forces 13 101 10 [1,4,0,9,0,2,0,6,0,7,8,3] [] Required := by
  refine splitGap ?_ step110182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110183⟩, True.intro⟩, step110184⟩, True.intro⟩, step110185⟩, True.intro⟩, step110186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57920 : Forces 13 101 10 [1,4,0,0,9,2,0,6,0,7,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57921 : Forces 13 101 10 [1,4,0,0,0,2,9,6,0,7,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57922 : Forces 13 101 10 [1,4,0,0,0,2,0,6,9,7,8,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step26504 : Forces 13 101 9 [1,4,0,0,0,2,0,6,0,7,8,3] [] Required := by
  refine splitGap ?_ step57917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57918⟩, step57919⟩, step57920⟩, True.intro⟩, step57921⟩, True.intro⟩, step57922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12040 : Forces 13 101 8 [1,4,0,0,0,2,0,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step26498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26499⟩, step26500⟩, step26501⟩, True.intro⟩, step26502⟩, True.intro⟩, step26503⟩, True.intro⟩, step26504⟩, True.intro⟩
  decide +kernel

end Pure13L101
