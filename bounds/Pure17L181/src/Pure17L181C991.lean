import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4009 : Forces 17 181 10 [1,3,0,0,0,0,0,8,9,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(379,p 0x218616cc52462905d54cf34618830c2),(24,p 0x2185d64c5245a905554cf2c518828c2),(307,p 0x2185d64c5245a9055344d2c518828c2),(24,p 0x2185b64c5245a9055344d2c518828c2),(18,p 0x217d964b5245a905533cd2c518828c2),(247,p 0x216d95cb52452904d134d24418820c2),(6,p 0x216d95cb52452904cf34b1c318818c2),(102,p 0xdb2cae529244f3491c318818c2),(42,p 0xdb2baa52923cd2c91c318818c2),(12,p 0x36cae52943cd2c91c318818c2),(42,p 0xcae52943cd2c91c318818c2)] ?_
  decide +kernel

theorem step11823 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,9,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a3262505d54cf34618830c2),(4,p 0x21861356a325a505d544f34618830c2),(12,p 0x2185d356a325a5055344f34518828c2),(8,p 0x216d9316a2e52504d13cb24418820c2),(4,p 0x6d964b5a8525244f3491c318818c2),(2,p 0x1b64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11824 : Forces 17 181 11 [1,3,10,0,0,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11825 : Forces 17 181 11 [1,3,0,10,0,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(270,p 0x10c309cb51931282eaa2414834618830c2),(135,p 0x10c2d98b5192d282a9a239482c518828c2),(136,p 0x10c2d98b5172d282a8a231482c518828c2),(135,p 0x10bac98b51729282689e31482c418820c2),(135,p 0x10bac98b51729282689a31482c418820c2),(135,p 0x10bac98b51729282689a314824418820c2),(270,p 0x10b6c98b51729282689a314824418820c2),(541,p 0x64b5ac79a294a)] ?_
  decide +kernel

theorem step52874 : Forces 17 181 13 [1,3,0,0,10,0,0,8,0,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282ea92628f34618830c2),(4,p 0x10c309ab5192d282ea90628f34618830c2),(12,p 0x10c2e9ab5192d282a990628f34518828c2),(8,p 0x10b6c98b51729282688e628b24418820c2),(4,p 0x36cb25ad429292278c62891c318818c2),(2,p 0x36c96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step52875 : Forces 17 181 13 [1,3,12,0,10,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step52876 : Forces 17 181 13 [1,3,0,12,10,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(403,p 0x86184d5a8c9894174c9314418834618830c2),(81,p 0x86174d5a8c9694154c8314398834518828c2),(81,p 0x8616cc5a8c96941544831439882c518828c2),(241,p 0x8616cc5a8b96941544831439882c518828c2),(81,p 0x85d64c5a8b96941544731431882c518828c2),(81,p 0x85d64c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step88650 : Forces 17 181 15 [1,3,0,0,10,12,0,8,0,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step88651 : Forces 17 181 15 [1,3,14,0,10,12,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step88652 : Forces 17 181 15 [1,3,0,14,10,12,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x430c272d464c4a0b94730939441c834618830c2),(322,p 0x430ba6ad464b4a0a92730839439c834518828c2),(323,p 0x21759316a2e52504c839841ca2c518828c2),(322,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step88653 : Forces 17 181 15 [1,3,0,0,10,12,14,8,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step88654 : Forces 17 181 15 [1,3,0,0,10,12,0,8,14,9,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step110053 : Forces 17 181 16 [1,3,0,0,10,12,0,8,0,9,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step110054 : Forces 17 181 16 [1,3,15,0,10,12,0,8,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step110055 : Forces 17 181 16 [1,3,0,15,10,12,0,8,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2185062c731464c4a0b94730939441c834618830c2),(159,p 0x10c26b16318a2e5a504c839841ca2c518828c2),(317,p 0x10ba6316318a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step110056 : Forces 17 181 16 [1,3,0,0,10,12,15,8,0,9,14,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step110057 : Forces 17 181 16 [1,3,0,0,10,12,0,8,15,9,14,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step110058 : Forces 17 181 16 [1,3,0,0,10,12,0,8,0,9,14,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step110059 : Forces 17 181 16 [1,3,0,0,10,12,0,8,0,9,14,0,15,6,5,2] [] Required := by
  refine priced 10003 [(494,p 0x10a0c58e628c98941728e612729134618830c2),(247,p 0x109ac58c628b96941520e610728d2c518828c2),(247,p 0x63185494a088e730b1c318818c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step88655 : Forces 17 181 15 [1,3,0,0,10,12,0,8,0,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110054⟩, step110055⟩, True.intro⟩, True.intro⟩, step110056⟩, True.intro⟩, step110057⟩, True.intro⟩, True.intro⟩, step110058⟩, step110059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110060 : Forces 17 181 16 [1,3,0,0,10,12,0,8,0,9,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step110061 : Forces 17 181 16 [1,3,15,0,10,12,0,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step110062 : Forces 17 181 16 [1,3,0,15,10,12,0,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 10003 [(270,p 0x2141ac4272d464c4a0b94730939441c83c618830c2),(271,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(270,p 0x2141ac3a62d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step138995 : Forces 17 181 17 [1,3,0,0,10,12,15,8,0,9,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138996 : Forces 17 181 17 [1,3,16,0,10,12,15,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step138997 : Forces 17 181 17 [1,3,0,16,10,12,15,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(370,p 0x2141ac3662d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step138998 : Forces 17 181 17 [1,3,0,0,10,12,15,8,16,9,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(451,p 0x42835884e5a862d2316816b39134618830c2),(75,p 0x2141ac3662d42d6916b40d2c518828c2),(76,p 0x2141ac3262d42d6916b40d2c518828c2),(75,p 0x2141ac3262d42d6916b40d2c418820c2),(902,p 0xe6b4b96b50b1c318818c2)] ?_
  decide +kernel

theorem step138999 : Forces 17 181 17 [1,3,0,0,10,12,15,8,0,9,16,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step139000 : Forces 17 181 17 [1,3,0,0,10,12,15,8,0,9,0,14,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step110063 : Forces 17 181 16 [1,3,0,0,10,12,15,8,0,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138996⟩, step138997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138998⟩, True.intro⟩, step138999⟩, True.intro⟩, step139000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110064 : Forces 17 181 16 [1,3,0,0,10,12,0,8,15,9,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(513,p 0x2141ac4272d4316918b41728e612729134618830c2),(256,p 0x2141ac3662d42d6916b41524e610728d2c518828c2),(513,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step139001 : Forces 17 181 17 [1,3,0,0,10,12,0,8,0,9,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(4,p 0x2141ac20d58d6a8c96941728e610728f34618830c2),(12,p 0x2141ac1cd58d6a8c96941524e610728f34518828c2),(8,p 0x84d6b0b94941320e60e728b24418820c2),(4,p 0x1ad68a4a488e73091c318818c2),(2,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step162765 : Forces 17 181 18 [1,3,16,0,10,12,0,8,0,9,15,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step162766 : Forces 17 181 18 [1,3,16,17,10,12,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0a92730839439c8),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step162767 : Forces 17 181 18 [1,3,16,0,10,12,17,8,0,9,15,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 29 ?_
  decide +kernel

theorem step174104 : Forces 17 181 19 [1,3,16,0,10,12,0,8,17,9,15,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8b94730939478c41862083102),(4,p 0x2141ac20d58d6a8b94730839478c41862083102),(12,p 0x2141ac1cd58d6a8a92730839478c41852082902),(8,p 0x84d6b0990730739458841842082102),(4,p 0x6b5a4473982108),(2,p 0x1ad68739c2108)] ?_
  decide +kernel

theorem step174105 : Forces 17 181 19 [1,3,16,18,10,12,0,8,17,9,15,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174106 : Forces 17 181 19 [1,3,16,0,10,12,18,8,17,9,15,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step174107 : Forces 17 181 19 [1,3,16,0,10,12,0,8,17,9,15,14,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step162768 : Forces 17 181 18 [1,3,16,0,10,12,0,8,17,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step174104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174105⟩, True.intro⟩, True.intro⟩, step174106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162769 : Forces 17 181 18 [1,3,16,0,10,12,0,8,0,9,15,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step139002 : Forces 17 181 17 [1,3,16,0,10,12,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162766⟩, True.intro⟩, True.intro⟩, step162767⟩, True.intro⟩, step162768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139003 : Forces 17 181 17 [1,3,0,16,10,12,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step139004 : Forces 17 181 17 [1,3,0,0,10,12,16,8,0,9,15,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step139005 : Forces 17 181 17 [1,3,0,0,10,12,0,8,16,9,15,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step139006 : Forces 17 181 17 [1,3,0,0,10,12,0,8,0,9,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110065 : Forces 17 181 16 [1,3,0,0,10,12,0,8,0,9,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step139001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139002⟩, step139003⟩, True.intro⟩, True.intro⟩, step139004⟩, True.intro⟩, step139005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110066 : Forces 17 181 16 [1,3,0,0,10,12,0,8,0,9,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a8c98941728e612728f34618830c2),(51,p 0x84d5a8c96941728e610728f34618830c2),(100,p 0x7cc5a8c96941724e610728f34518828c2),(244,p 0x74c5a8c96941524e610728f34518828c2),(99,p 0x74c5a8c96941524e610728f2c518828c2),(300,p 0x64c5a8b94941320e60e728d24418820c2),(191,p 0x325ad45494a088e730b24318818c2),(4,p 0x325ad45494a088e730b1c318818c2),(4,p 0xc96b50a4a488e730b1c318818c2),(144,p 0xc96b50a4a488e73091c318818c2),(78,p 0x5ad625290e73891c318818c2),(27,p 0xb5ac4a521ce71218c6)] ?_
  decide +kernel

theorem step88656 : Forces 17 181 15 [1,3,0,0,10,12,0,8,0,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110061⟩, step110062⟩, True.intro⟩, True.intro⟩, step110063⟩, True.intro⟩, step110064⟩, True.intro⟩, step110065⟩, True.intro⟩, step110066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88657 : Forces 17 181 15 [1,3,0,0,10,12,0,8,0,9,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a8c96941524e610728f34518828c2),(1,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71460 : Forces 17 181 14 [1,3,0,0,10,12,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88651⟩, step88652⟩, True.intro⟩, True.intro⟩, step88653⟩, True.intro⟩, step88654⟩, True.intro⟩, step88655⟩, step88656⟩, step88657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52877 : Forces 17 181 13 [1,3,0,0,10,12,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71460
  decide +kernel

theorem step88658 : Forces 17 181 15 [1,3,0,0,10,0,12,8,0,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step88659 : Forces 17 181 15 [1,3,14,0,10,0,12,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1294863182108)] ?_
  decide +kernel

theorem step88660 : Forces 17 181 15 [1,3,0,14,10,0,12,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(278,p 0x430ba6ad464b4a05a4e4c831439882c518828c2),(278,p 0x430b662d45cb4a0524e4c831439882c518828c2),(277,p 0x430b262d45cb4a0524e4c831439882c518828c2),(278,p 0x430b262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step88661 : Forces 17 181 15 [1,3,0,0,10,14,12,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2185b316a2e5a50292712930d2c518828c2),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step88662 : Forces 17 181 15 [1,3,0,0,10,0,12,8,14,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(252,p 0x430ba62d4316916b40b59ca92628f2c518828c2),(440,p 0x430ba62d4316916b40b59c990628f2c518828c2),(251,p 0x2185b316a18b48b5a0990628f2c518828c2),(63,p 0x85d64b5a888e628b1c318818c2),(126,p 0x6d964b5a878c62891c318818c2),(315,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step110067 : Forces 17 181 16 [1,3,0,0,10,0,12,8,0,9,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step110068 : Forces 17 181 16 [1,3,15,0,10,0,12,8,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step110069 : Forces 17 181 16 [1,3,0,15,10,0,12,8,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 9998 [(145,p 0x2185062c831464c4a05a4e54931441883c718838c2),(435,p 0x2184d62c631464b4a0524e4c831439882c518828c2),(290,p 0x2184d62c631464b4a0524e44831439882c518828c2),(96,p 0x2184d62c63145ca4a0524e44831439882c518828c2),(48,p 0x2174c62c63145ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step139007 : Forces 17 181 17 [1,3,0,0,10,15,12,8,0,9,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step139008 : Forces 17 181 17 [1,3,16,0,10,15,12,8,0,9,14,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step139009 : Forces 17 181 17 [1,3,0,16,10,15,12,8,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 51 [(2,p 0x861418b1ac519312816938a4984a4a34618830c2),(2,p 0x2184d62c63145cb4a0524e2c518828c2),(1,p 0x217cc62c63145ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step139010 : Forces 17 181 17 [1,3,0,0,10,15,12,8,16,9,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step162770 : Forces 17 181 18 [1,3,0,0,10,15,12,8,0,9,14,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step162771 : Forces 17 181 18 [1,3,17,0,10,15,12,8,0,9,14,16,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step162772 : Forces 17 181 18 [1,3,0,17,10,15,12,8,0,9,14,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step162773 : Forces 17 181 18 [1,3,0,0,10,15,12,8,17,9,14,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step162774 : Forces 17 181 18 [1,3,0,0,10,15,12,8,0,9,14,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step139011 : Forces 17 181 17 [1,3,0,0,10,15,12,8,0,9,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162771⟩, step162772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139012 : Forces 17 181 17 [1,3,0,0,10,15,12,8,0,9,14,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step110070 : Forces 17 181 16 [1,3,0,0,10,15,12,8,0,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139008⟩, step139009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139010⟩, True.intro⟩, True.intro⟩, step139011⟩, step139012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110071 : Forces 17 181 16 [1,3,0,0,10,0,12,8,15,9,14,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step139013 : Forces 17 181 17 [1,3,0,0,10,0,12,8,0,9,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step139014 : Forces 17 181 17 [1,3,16,0,10,0,12,8,0,9,14,15,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step139015 : Forces 17 181 17 [1,3,0,16,10,0,12,8,0,9,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(370,p 0x8506b06b565ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step139016 : Forces 17 181 17 [1,3,0,0,10,16,12,8,0,9,14,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step139017 : Forces 17 181 17 [1,3,0,0,10,0,12,8,16,9,14,15,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x2141ac1cd58d6a8990628f2c518828c2),(714,p 0x10a0d60d6ac990628f2c518828c2),(477,p 0xe6b478c62891c318818c2)] ?_
  decide +kernel

theorem step139018 : Forces 17 181 17 [1,3,0,0,10,0,12,8,0,9,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110072 : Forces 17 181 16 [1,3,0,0,10,0,12,8,0,9,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139014⟩, step139015⟩, True.intro⟩, step139016⟩, True.intro⟩, True.intro⟩, step139017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110073 : Forces 17 181 16 [1,3,0,0,10,0,12,8,0,9,14,0,15,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x109cc58c628b96940a49c990628f2c518828c2),(834,p 0x63185494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step88663 : Forces 17 181 15 [1,3,0,0,10,0,12,8,0,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110068⟩, step110069⟩, True.intro⟩, step110070⟩, True.intro⟩, True.intro⟩, step110071⟩, True.intro⟩, True.intro⟩, step110072⟩, step110073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88664 : Forces 17 181 15 [1,3,0,0,10,0,12,8,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b96940a49c990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step88665 : Forces 17 181 15 [1,3,0,0,10,0,12,8,0,9,0,0,14,6,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step71461 : Forces 17 181 14 [1,3,0,0,10,0,12,8,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88659⟩, step88660⟩, True.intro⟩, step88661⟩, True.intro⟩, True.intro⟩, step88662⟩, True.intro⟩, step88663⟩, step88664⟩, step88665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52878 : Forces 17 181 13 [1,3,0,0,10,0,12,8,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71461
  decide +kernel

theorem step52879 : Forces 17 181 13 [1,3,0,0,10,0,0,8,12,9,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(115,p 0x86184e5a862d231682ea92628f34618830c2),(345,p 0x86184d5a862d231682ea92628f34618830c2),(115,p 0x86174c5a862d22d682a990628d2c518828c2),(115,p 0x86164c5a85ad22d682a990628d2c518828c2),(115,p 0x86164c5a85ad22d682a890628d2c518828c2),(459,p 0x1d6572d6a2268c628b1c318818c2),(115,p 0x64b5ac39ce)] ?_
  decide +kernel

theorem step88666 : Forces 17 181 15 [1,3,0,0,10,0,0,8,0,9,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step88667 : Forces 17 181 15 [1,3,14,0,10,0,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a523c63182108)] ?_
  decide +kernel

theorem step88668 : Forces 17 181 15 [1,3,0,14,10,0,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9997 [(392,p 0x430a0c58e628c989417549314418834618830c2),(196,p 0x4309ac58c628c96941544831431882c518828c2),(131,p 0x4309ac58c628b96941344831431882c518828c2),(261,p 0x42e98c58c628b96941344831431882c518828c2)] ?_
  decide +kernel

theorem step110074 : Forces 17 181 16 [1,3,0,0,10,14,0,8,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step110075 : Forces 17 181 16 [1,3,15,0,10,14,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step110076 : Forces 17 181 16 [1,3,0,15,10,14,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(472,p 0x2185062c731464c4a0b94730939441c834618830c2),(94,p 0x2184d62c63145cb4a0a90730839439c834518828c2),(94,p 0x10c26b16318a2e5a504c839841ca2c518828c2),(189,p 0x10ba6316318a2e5a504c839841ca2c518828c2),(94,p 0x10ba6316318a2e5a504c839839ca2c518828c2)] ?_
  decide +kernel

theorem step139019 : Forces 17 181 17 [1,3,0,0,10,14,15,8,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step139020 : Forces 17 181 17 [1,3,16,0,10,14,15,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step139021 : Forces 17 181 17 [1,3,0,16,10,14,15,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 5002 [(230,p 0x861418b1cc519312816938a4984a4a34618830c2),(115,p 0x2184d62c63145cb4a0524e2c518828c2),(115,p 0x2174c62c63145cb4a04a4e2c518828c2),(57,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step139022 : Forces 17 181 17 [1,3,0,0,10,14,15,8,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step139023 : Forces 17 181 17 [1,3,0,0,10,14,15,8,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step139024 : Forces 17 181 17 [1,3,0,0,10,14,15,8,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step110077 : Forces 17 181 16 [1,3,0,0,10,14,15,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139020⟩, step139021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139022⟩, True.intro⟩, True.intro⟩, step139023⟩, step139024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110078 : Forces 17 181 16 [1,3,0,0,10,14,0,8,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step110079 : Forces 17 181 16 [1,3,0,0,10,14,0,8,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step110080 : Forces 17 181 16 [1,3,0,0,10,14,0,8,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88669 : Forces 17 181 15 [1,3,0,0,10,14,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110075⟩, step110076⟩, True.intro⟩, True.intro⟩, step110077⟩, True.intro⟩, step110078⟩, True.intro⟩, True.intro⟩, step110079⟩, step110080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110081 : Forces 17 181 16 [1,3,0,0,10,0,14,8,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step110082 : Forces 17 181 16 [1,3,15,0,10,0,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step110083 : Forces 17 181 16 [1,3,0,15,10,0,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x2185062c731464c4a05a4e549314418834618830c2),(445,p 0x2184d62c63145cb4a0524e44831431882c518828c2),(222,p 0x2174c62c63145cb4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step139025 : Forces 17 181 17 [1,3,0,0,10,15,14,8,0,9,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step139026 : Forces 17 181 17 [1,3,16,0,10,15,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step162775 : Forces 17 181 18 [1,3,0,16,10,15,14,8,0,9,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step162776 : Forces 17 181 18 [1,3,17,16,10,15,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step162777 : Forces 17 181 18 [1,3,0,16,10,15,14,8,17,9,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step162778 : Forces 17 181 18 [1,3,0,16,10,15,14,8,0,9,12,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 29 ?_
  decide +kernel

theorem step162779 : Forces 17 181 18 [1,3,0,16,10,15,14,8,0,9,12,0,17,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x109cc58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step139027 : Forces 17 181 17 [1,3,0,16,10,15,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162777⟩, True.intro⟩, True.intro⟩, step162778⟩, step162779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139028 : Forces 17 181 17 [1,3,0,0,10,15,14,8,16,9,12,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step139029 : Forces 17 181 17 [1,3,0,0,10,15,14,8,0,9,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step139030 : Forces 17 181 17 [1,3,0,0,10,15,14,8,0,9,12,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step110084 : Forces 17 181 16 [1,3,0,0,10,15,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139026⟩, step139027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139028⟩, True.intro⟩, True.intro⟩, step139029⟩, step139030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110085 : Forces 17 181 16 [1,3,0,0,10,0,14,8,15,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10c28316398a18c48c620a92629134618830c2),(392,p 0x861358b18c50c624990628d2c518828c2),(392,p 0x74c63068c628b1c318818c2),(197,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step139031 : Forces 17 181 17 [1,3,0,0,10,0,14,8,0,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step139032 : Forces 17 181 17 [1,3,16,0,10,0,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step139033 : Forces 17 181 17 [1,3,0,16,10,0,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 10002 [(364,p 0x10a0d6106ac735464c4a05a4e549314418834618830c2),(545,p 0x8506b06b5664b4a0524e44831431882c518828c2),(727,p 0x631818c6)] ?_
  decide +kernel

theorem step139034 : Forces 17 181 17 [1,3,0,0,10,16,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step139035 : Forces 17 181 17 [1,3,0,0,10,0,14,8,16,9,12,15,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d58f6a8a92629134618830c2),(1429,p 0xe6b468c628b1c318818c2)] ?_
  decide +kernel

theorem step139036 : Forces 17 181 17 [1,3,0,0,10,0,14,8,0,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110086 : Forces 17 181 16 [1,3,0,0,10,0,14,8,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step139031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139032⟩, step139033⟩, True.intro⟩, step139034⟩, True.intro⟩, True.intro⟩, step139035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110087 : Forces 17 181 16 [1,3,0,0,10,0,14,8,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88670 : Forces 17 181 15 [1,3,0,0,10,0,14,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110082⟩, step110083⟩, True.intro⟩, step110084⟩, True.intro⟩, True.intro⟩, step110085⟩, True.intro⟩, True.intro⟩, step110086⟩, step110087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88671 : Forces 17 181 15 [1,3,0,0,10,0,0,8,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x430a0c58e628631231882ea92629134618830c2),(392,p 0x2184d62c631431892a990628d2c518828c2),(392,p 0x1d318c2268c628b1c318818c2),(197,p 0x6cc63078c63091c318818c2)] ?_
  decide +kernel

theorem step88672 : Forces 17 181 15 [1,3,0,0,10,0,0,8,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 10000 [(128,p 0x42835841ab20d51931282ea92629134618830c2),(385,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(257,p 0x1ad6894a488c63091c318818c2),(256,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step88673 : Forces 17 181 15 [1,3,0,0,10,0,0,8,0,9,12,0,14,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x21418b1ec51931282ea92629134618830c2),(500,p 0x21358b18c5172d282a890628d2c518828c2),(167,p 0xc98c59525282278c628b1c318818c2),(167,p 0x18c61525282268c628b1c318818c2),(166,p 0x631829292268c62891c318818c2)] ?_
  decide +kernel

theorem step71462 : Forces 17 181 14 [1,3,0,0,10,0,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88667⟩, step88668⟩, True.intro⟩, step88669⟩, step88670⟩, True.intro⟩, step88671⟩, True.intro⟩, True.intro⟩, step88672⟩, step88673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52880 : Forces 17 181 13 [1,3,0,0,10,0,0,8,0,9,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71462
  decide +kernel

theorem step88674 : Forces 17 181 15 [1,3,0,0,10,0,0,8,0,9,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step88675 : Forces 17 181 15 [1,3,14,0,10,0,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a523c63182108)] ?_
  decide +kernel

theorem step88676 : Forces 17 181 15 [1,3,0,14,10,0,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x42835884e5a8c989417549314418834618830c2),(667,p 0x42835864c5a8b96941544831431882c518828c2)] ?_
  decide +kernel

theorem step110088 : Forces 17 181 16 [1,3,0,0,10,14,0,8,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step110089 : Forces 17 181 16 [1,3,15,0,10,14,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step110090 : Forces 17 181 16 [1,3,0,15,10,14,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10007 [(313,p 0x2141ac4272d464c4a0b94730939441c834618830c2),(625,p 0x10a0d61b316a2e5a5054839841ca2c518828c2),(625,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step139037 : Forces 17 181 17 [1,3,0,0,10,14,15,8,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step139038 : Forces 17 181 17 [1,3,16,0,10,14,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d98b5192d2814938949868a41852082902),(370,p 0x4283586cc5a8b94940a49c68a41852082902)] ?_
  decide +kernel

theorem step139039 : Forces 17 181 17 [1,3,0,16,10,14,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(370,p 0x2141ac3662d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step139040 : Forces 17 181 17 [1,3,0,0,10,14,15,8,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139041 : Forces 17 181 17 [1,3,0,0,10,14,15,8,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step139042 : Forces 17 181 17 [1,3,0,0,10,14,15,8,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step110091 : Forces 17 181 16 [1,3,0,0,10,14,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139038⟩, step139039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139040⟩, True.intro⟩, step139041⟩, True.intro⟩, step139042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110092 : Forces 17 181 16 [1,3,0,0,10,14,0,8,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step110093 : Forces 17 181 16 [1,3,0,0,10,14,0,8,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step110094 : Forces 17 181 16 [1,3,0,0,10,14,0,8,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step88677 : Forces 17 181 15 [1,3,0,0,10,14,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110089⟩, step110090⟩, True.intro⟩, True.intro⟩, step110091⟩, True.intro⟩, step110092⟩, True.intro⟩, step110093⟩, True.intro⟩, step110094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88678 : Forces 17 181 15 [1,3,0,0,10,0,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(312,p 0x42835884e5a8c98940b49ca92629134618830c2),(313,p 0x4283586cc5a8c96940a49c990628d2c518828c2),(313,p 0x4283586cc5a8b96940a49c890628d2c518828c2),(625,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step88679 : Forces 17 181 15 [1,3,0,0,10,0,0,8,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step88680 : Forces 17 181 15 [1,3,0,0,10,0,0,8,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 10000 [(128,p 0x42835841ab20d51931282ea92629134618830c2),(385,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(257,p 0x1ad6894a488c63091c318818c2),(256,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step88681 : Forces 17 181 15 [1,3,0,0,10,0,0,8,0,9,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step71463 : Forces 17 181 14 [1,3,0,0,10,0,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88675⟩, step88676⟩, True.intro⟩, step88677⟩, step88678⟩, True.intro⟩, step88679⟩, True.intro⟩, step88680⟩, True.intro⟩, step88681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52881 : Forces 17 181 13 [1,3,0,0,10,0,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71463
  decide +kernel

theorem step52882 : Forces 17 181 13 [1,3,0,0,10,0,0,8,0,9,0,0,12,6,5,2] [] Required := by
  refine priced 84 [(4,p 0x4309cb5192d282ea92628f34618830c2),(3,p 0x42d98b5172d282a890628d2c518828c2),(1,p 0x32c96b51525282278c628b1c318818c2),(1,p 0x32b96b51525282268c628b1c318818c2),(1,p 0xcae5ad429292268c62891c318818c2)] ?_
  decide +kernel

theorem step28754 : Forces 17 181 12 [1,3,0,0,10,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52875⟩, step52876⟩, True.intro⟩, step52877⟩, step52878⟩, True.intro⟩, step52879⟩, True.intro⟩, step52880⟩, step52881⟩, step52882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11826 : Forces 17 181 11 [1,3,0,0,10,0,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28754
  decide +kernel

theorem step52883 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282e51cc4cf34618830c2),(4,p 0x10c309ab5192d282e51cc44f34618830c2),(12,p 0x10c2e9ab5192d282a49cc44f34518828c2),(8,p 0x10b6c98b51729282641cc3cb24418820c2),(4,p 0x36cb25ad429292239cc3491c318818c2),(2,p 0x36c96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step52884 : Forces 17 181 13 [1,3,12,0,0,10,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step52885 : Forces 17 181 13 [1,3,0,12,0,10,0,8,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x86184e5a8c98941728e626414834618830c2),(416,p 0x85b64c5a8b94941320e61e314824418820c2),(417,p 0x85b64c5a8a94941120e61a314824418820c2),(417,p 0x6318)] ?_
  decide +kernel

end Pure17L181
